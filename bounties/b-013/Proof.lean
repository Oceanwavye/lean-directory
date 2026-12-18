import FoundraSpendQuota

open LeanSVM LeanSVM.Verify
open Foundra.SpendQuota

/-- A computation whose errors are never code 0. -/
def ErrNZ {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (code : UInt64) (s' : SvmState), m s = .err code s' → code ≠ 0

theorem errNZ_pure {α : Type} (a : α) : ErrNZ (SolanaM.pure a) := by
  intro s code s' h; cases h
theorem errNZ_fail {α : Type} {code : UInt64} (h : code ≠ 0) : ErrNZ (SolanaM.fail code : SolanaM α) := by
  intro s c s' he; cases he; exact h
theorem errNZ_require {cond : Bool} {code : UInt64} (h : code ≠ 0) :
    ErrNZ (SolanaM.require cond code) := by
  intro s c s' he
  unfold SolanaM.require at he
  cases cond with
  | true => cases he
  | false => cases he; exact h
theorem errNZ_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNZ m) (hf : ∀ a, ErrNZ (f a)) : ErrNZ (m >>= f) := by
  intro s code s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st => rw [hm_eq] at h; have hne := hm s c st hm_eq; cases h; exact hne
  | ok a s1 => rw [hm_eq] at h; exact hf a s1 code s' h
theorem errNZ_ite {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α}
    (ht : ErrNZ t) (he : ErrNZ e) : ErrNZ (if c then t else e) := by
  intro s code s' h
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact ht s code s' h
  · exact he s code s' h
theorem errNZ_rawLoadU8 (p : Ptr) : ErrNZ (rawLoadU8 p) := by
  intro s code s' h; unfold rawLoadU8 at h; cases h
theorem errNZ_rawLoadU64 (p : Ptr) : ErrNZ (rawLoadU64 p) := by
  intro s code s' h; unfold rawLoadU64 at h; cases h
theorem errNZ_rawStoreU64 (p v : UInt64) : ErrNZ (rawStoreU64 p v) := by
  intro s code s' h; unfold rawStoreU64 at h; cases h
theorem errNZ_loadU64 (p off : UInt64) : ErrNZ (loadU64 p off) := errNZ_rawLoadU64 _
theorem errNZ_nextCursor (acc : AccountView) : ErrNZ (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact errNZ_bind (errNZ_rawLoadU8 _) fun _ =>
    errNZ_ite (errNZ_bind (errNZ_rawLoadU64 _) fun _ => errNZ_pure _) (errNZ_pure _)
theorem errNZ_skipAccounts (cursor : Ptr) (rem : UInt64) : ErrNZ (Input.skipAccounts cursor rem) := by
  intro s code s' h
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      Input.skipAccounts c r s = .err code s' → code ≠ 0 from
    this rem.toNat rem cursor rfl h
  intro n
  induction n with
  | zero =>
    intro r c hr hok
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at hok
    unfold Input.skipAccounts at hok
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok
  | succ k ih =>
    intro r c hr hok
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at hok
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at hok
    cases hnc : AccountView.nextCursor c s with
    | err e st => rw [hnc] at hok; have hne := errNZ_nextCursor c s e st hnc; cases hok; exact hne
    | ok nxt s1 =>
      rw [hnc] at hok
      have hs1 : s1 = s := PureM.nextCursor c s nxt s1 hnc
      rw [hs1] at hok
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (r - 1) nxt hrsub hok
theorem errNZ_parse2 (input : Ptr) : ErrNZ (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  exact errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_require (by decide)) fun _ =>
    errNZ_bind (errNZ_nextCursor _) fun _ =>
    errNZ_bind (errNZ_nextCursor _) fun _ =>
    errNZ_bind (errNZ_skipAccounts _ _) fun _ =>
    errNZ_bind (errNZ_rawLoadU64 _) fun _ => errNZ_pure _
theorem errNZ_pubkeyEq (p1 p2 : Ptr) : ErrNZ (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_ite (errNZ_pure _) ?_
  refine errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_ite (errNZ_pure _) ?_
  refine errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_ite (errNZ_pure _) ?_
  exact errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_rawLoadU64 _) fun _ => errNZ_pure _
theorem errNZ_requireKeyEq (p1 p2 : Ptr) {err : UInt64} (h : err ≠ 0) :
    ErrNZ (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact errNZ_bind (errNZ_pubkeyEq _ _) fun _ => errNZ_require h
theorem errNZ_requireSigner (acc : AccountView) {err : UInt64} (h : err ≠ 0) :
    ErrNZ (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact errNZ_bind (errNZ_bind (errNZ_rawLoadU8 _) fun _ => errNZ_pure _) fun _ => errNZ_require h
theorem errNZ_requireWritable (acc : AccountView) {err : UInt64} (h : err ≠ 0) :
    ErrNZ (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable AccountView.isWritable
  exact errNZ_bind (errNZ_bind (errNZ_rawLoadU8 _) fun _ => errNZ_pure _) fun _ => errNZ_require h
theorem errNZ_requireNonDup (acc : AccountView) {err : UInt64} (h : err ≠ 0) :
    ErrNZ (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact errNZ_bind (errNZ_rawLoadU8 _) fun _ => errNZ_require h
theorem errNZ_readDataU64 (acc : AccountView) (off : UInt64) :
    ErrNZ (AccountView.readDataU64 acc off) := errNZ_rawLoadU64 _
theorem errNZ_writeDataU64 (acc : AccountView) (off v : UInt64) :
    ErrNZ (AccountView.writeDataU64 acc off v) := errNZ_rawStoreU64 _ _
theorem errNZ_pubkeyCopy (dst src : Ptr) : ErrNZ (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_rawStoreU64 _ _) fun _ =>
    errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_rawStoreU64 _ _) fun _ =>
    errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_rawStoreU64 _ _) fun _ =>
    errNZ_bind (errNZ_rawLoadU64 _) fun _ => errNZ_rawStoreU64 _ _
theorem errNZ_initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    ErrNZ (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine errNZ_bind (errNZ_requireSigner _ (by decide)) fun _ =>
    errNZ_bind (errNZ_readDataU64 _ _) fun _ =>
    errNZ_bind (errNZ_require (by decide)) fun _ =>
    errNZ_bind (errNZ_require (by decide)) fun _ =>
    errNZ_bind (errNZ_pubkeyCopy _ _) fun _ =>
    errNZ_bind (errNZ_writeDataU64 _ _ _) fun _ =>
    errNZ_bind (errNZ_writeDataU64 _ _ _) fun _ =>
    errNZ_bind (errNZ_writeDataU64 _ _ _) fun _ =>
    errNZ_bind (errNZ_writeDataU64 _ _ _) fun _ => errNZ_writeDataU64 _ _ _
theorem errNZ_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNZ (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  refine errNZ_ite (errNZ_fail (by decide)) ?_
  refine errNZ_ite (errNZ_fail (by decide)) ?_
  refine errNZ_ite (errNZ_fail (by decide)) ?_
  exact errNZ_ite (errNZ_fail (by decide)) (errNZ_pure _)
theorem errNZ_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    ErrNZ (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine errNZ_bind (errNZ_readDataU64 _ _) fun _ =>
    errNZ_bind (errNZ_require (by decide)) fun _ =>
    errNZ_bind (errNZ_requireKeyEq _ _ (by decide)) fun _ =>
    errNZ_bind (errNZ_readDataU64 _ _) fun _ =>
    errNZ_bind (errNZ_readDataU64 _ _) fun _ =>
    errNZ_bind (errNZ_readDataU64 _ _) fun _ =>
    errNZ_bind (errNZ_readDataU64 _ _) fun _ =>
    errNZ_bind (errNZ_reserve _ _ _ _ _ _) fun _ =>
    errNZ_bind (errNZ_writeDataU64 _ _ _) fun _ => errNZ_writeDataU64 _ _ _
theorem errNZ_entrypoint (input : Ptr) : ErrNZ (entrypoint input) := by
  unfold entrypoint Input.numAccounts AccountView.dataLen
  refine errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_require (by decide)) fun _ =>
    errNZ_bind (errNZ_parse2 _) fun _ =>
    errNZ_bind (errNZ_require (by decide)) fun _ =>
    errNZ_bind (errNZ_requireNonDup _ (by decide)) fun _ =>
    errNZ_bind (errNZ_requireNonDup _ (by decide)) fun _ =>
    errNZ_bind (errNZ_requireWritable _ (by decide)) fun _ =>
    errNZ_bind (errNZ_requireSigner _ (by decide)) fun _ =>
    errNZ_bind (errNZ_requireKeyEq _ _ (by decide)) fun _ =>
    errNZ_bind (errNZ_rawLoadU64 _) fun _ =>
    errNZ_bind (errNZ_require (by decide)) fun _ =>
    errNZ_bind (errNZ_loadU64 _ _) fun _ =>
    errNZ_bind (errNZ_loadU64 _ _) fun _ =>
    errNZ_bind (errNZ_loadU64 _ _) fun _ =>
    errNZ_ite (errNZ_initializeQuota _ _ _ _) ?_
  exact errNZ_ite (errNZ_reserveQuota _ _ _ _) (errNZ_fail (by decide))

theorem parse2_components (input authority : Ptr) (state : SvmState)
    (r : AccountView × AccountView × ByteSlice × Ptr) (s' : SvmState)
    (_hcount : state.readU64 input = 2)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (h : Input.parse2 input state = .ok r s') :
    r.1 = Input.firstAccount input ∧ r.2.1 = authority ∧ s' = state := by
  unfold Input.parse2 Input.numAccounts at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff] at h
  rcases h with ⟨n, s1, ⟨hn, hs1⟩, u0, s2, ⟨hreq, hs2⟩, hrest⟩
  rw [hs2, hs1] at hrest
  subst hn
  -- hrest : (do let acc1 ← nextCursor ... ) state = ok r s'
  rcases hrest with ⟨acc1, s3, hacc1, hrest⟩
  rw [second] at hacc1
  cases hacc1
  rcases hrest with ⟨after1, s4, hafter1, hrest⟩
  have hs4 : s4 = state := PureM.nextCursor _ state after1 s4 hafter1
  rw [hs4] at hrest
  rcases hrest with ⟨after, s5, hskip, hrest⟩
  have hs5 : s5 = state := PureM.skipAccounts _ _ state after s5 hskip
  rw [hs5] at hrest
  simp only [pure_ok_iff] at hrest
  rcases hrest with ⟨ixLen, s6, ⟨hix, hs6⟩, hr, hs'⟩
  exact ⟨by rw [hr], by rw [hr], hs'.trans hs6⟩

theorem initializeQuota_not_ok_of_version_one (quota authority : AccountView)
    (budget perRequest : UInt64) (state result : SvmState)
    (initialized : state.readU64 (AccountView.dataPtr quota) = 1) :
    initializeQuota quota authority budget perRequest state ≠ .ok () result := by
  intro h
  unfold initializeQuota at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨u1, s1, hsign, hrest⟩
  have hs1 : s1 = state := (requireSigner_ok_iff quota _ state s1).mp hsign |>.2
  rw [hs1] at hrest
  simp only [AccountView.readDataU64, rawLoadU64_ok_iff, require_ok_iff] at hrest
  rcases hrest with ⟨version, s2, ⟨hver, hs2⟩, u2, s3, ⟨hreq, hs3⟩, hrest2⟩
  subst hver
  have hversion : state.readU64 (quota + (ABI.accDataOffset + 0)) = 1 := by
    have : AccountView.dataPtr quota = quota + ABI.accDataOffset := rfl
    rw [this] at initialized
    simpa using initialized
  rw [hversion] at hreq
  cases hreq

theorem reserveQuotaStepAux (quota authority : AccountView) (sequence amount : UInt64)
    (state : SvmState) :
    let base := AccountView.dataPtr quota
    reserveQuota quota authority sequence amount state =
      if state.readU64 base ≠ 1 then .err Err.uninitializedAccount state
      else if readPubkey state (base + authorityOffset) ≠ readPubkey state (AccountView.keyPtr authority)
        then .err Err.incorrectProgramId state
      else match reserve (state.readU64 (base + budgetOffset))
          (state.readU64 (base + perRequestOffset)) (state.readU64 (base + reservedOffset))
          (state.readU64 (base + sequenceOffset)) sequence amount state with
        | .ok values next =>
          .ok () ((next.writeU64 (base + reservedOffset) values.1).writeU64 (base + sequenceOffset) values.2)
        | .err code next => .err code next := by
  let keyPtr := quota + ABI.accDataOffset + authorityOffset
  have keyCheck := (pubkeyEq_ok_iff keyPtr (AccountView.keyPtr authority)
    (decide (readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)))
    state state).mpr ⟨rfl, rfl⟩
  by_cases initialized : state.readU64 (quota + ABI.accDataOffset) = 1
  · by_cases key : readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, AccountView.writeDataU64, rawLoadU64,
        rawStoreU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, ← UInt64.add_assoc,
        AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) = _ from key]
      let base := quota + ABI.accDataOffset
      generalize reserve (state.readU64 (base + budgetOffset)) (state.readU64 (base + perRequestOffset))
        (state.readU64 (base + reservedOffset)) (state.readU64 (base + sequenceOffset)) sequence amount state = outcome
      cases outcome <;> rfl
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) ≠ _ from key]
  · simp [reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
      SolanaM.require, SolanaM.fail, AccountView.dataPtr, initialized]

theorem reserveQuota_key_eq (quota authority : AccountView) (sequence amount : UInt64) (state result : SvmState)
    (accepted : SolanaM.runEntry (reserveQuota quota authority sequence amount) state = (0, result)) :
    readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority) := by
  have step := reserveQuotaStepAux quota authority sequence amount state
  unfold SolanaM.runEntry at accepted
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · by_cases key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · exact key
    · rw [show reserveQuota quota authority sequence amount state = .err Err.incorrectProgramId state by
        simpa [initialized, key] using step] at accepted
      simp [Err.incorrectProgramId] at accepted
  · rw [show reserveQuota quota authority sequence amount state = .err Err.uninitializedAccount state by
      simpa [initialized] using step] at accepted
    simp [Err.uninitializedAccount] at accepted

/-- A computation that changes no memory byte outside `[base, base + 72)`. -/
def FrameWithin {α : Type} (base : UInt64) (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (a : α) (result : SvmState), m s = .ok a result →
    ∀ addr : UInt64, addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat →
      result.readU8 addr = s.readU8 addr

theorem frame_pure {α : Type} (base : UInt64) (a : α) : FrameWithin base (SolanaM.pure a) := by
  intro s b result h addr _
  cases h; rfl
theorem frame_fail {α : Type} (base : UInt64) (code : UInt64) :
    FrameWithin base (SolanaM.fail code : SolanaM α) := by
  intro s b result h addr _
  cases h
theorem frame_require (base : UInt64) (cond : Bool) (code : UInt64) :
    FrameWithin base (SolanaM.require cond code) := by
  intro s b result h addr _
  unfold SolanaM.require at h
  cases cond with
  | true => cases h; rfl
  | false => cases h
theorem frame_bind {α β : Type} {base : UInt64} {m : SolanaM α} {f : α → SolanaM β}
    (hm : FrameWithin base m) (hf : ∀ a, FrameWithin base (f a)) :
    FrameWithin base (m >>= f) := by
  intro s b result h addr hout
  change SolanaM.bind m f s = .ok b result at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st => rw [hm_eq] at h; cases h
  | ok a s1 =>
    rw [hm_eq] at h
    rw [hf a s1 b result h addr hout, hm s a s1 hm_eq addr hout]
theorem frame_ite {α : Type} {base : UInt64} {c : Prop} [Decidable c] {t e : SolanaM α}
    (ht : FrameWithin base t) (he : FrameWithin base e) :
    FrameWithin base (if c then t else e) := by
  intro s b result h addr hout
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact ht s b result h addr hout
  · exact he s b result h addr hout
theorem frame_rawLoadU8 (base p : UInt64) : FrameWithin base (rawLoadU8 p) := by
  intro s b result h addr _
  unfold rawLoadU8 at h; cases h; rfl
theorem frame_rawLoadU64 (base p : UInt64) : FrameWithin base (rawLoadU64 p) := by
  intro s b result h addr _
  unfold rawLoadU64 at h; cases h; rfl
theorem frame_rawStoreU64_within {base off : UInt64} (fits : base.toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) (v : UInt64) :
    FrameWithin base (rawStoreU64 (base + off) v) := by
  intro s b result h addr hout
  unfold rawStoreU64 at h
  cases h
  unfold SvmState.readU8
  apply mem_writeU64_outside_span
  · have hoffNat : (base + off).toNat = base.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    omega
  · intro hin
    unfold inSpan at hin
    have hoffNat : (base + off).toNat = base.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have h8nat : (8 : UInt64).toNat = 8 := rfl
    rw [hoffNat, h8nat] at hin
    rcases hout with hlt | hge <;> omega
theorem frame_writeDataU64 {quota : AccountView} {off : UInt64}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) (v : UInt64) :
    FrameWithin (AccountView.dataPtr quota) (AccountView.writeDataU64 quota off v) := by
  unfold AccountView.writeDataU64 AccountView.dataPtr
  have haddr : quota + (ABI.accDataOffset + off) = (quota + ABI.accDataOffset) + off := by
    rw [UInt64.add_assoc]
  rw [haddr]
  exact frame_rawStoreU64_within fits hoff v
theorem frame_readDataU64 (base : UInt64) (acc : AccountView) (off : UInt64) :
    FrameWithin base (AccountView.readDataU64 acc off) := frame_rawLoadU64 _ _
theorem frame_requireSigner (base : UInt64) (acc : AccountView) (err : UInt64) :
    FrameWithin base (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact frame_bind (frame_bind (frame_rawLoadU8 _ _) fun _ => frame_pure _ _) fun _ =>
    frame_require _ _ _
theorem frame_requireKeyEq (base : UInt64) (p1 p2 : Ptr) (err : UInt64) :
    FrameWithin base (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq pubkeyEq
  refine frame_bind ?_ fun _ => frame_require _ _ _
  refine frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_ite (frame_pure _ _) ?_
  refine frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_ite (frame_pure _ _) ?_
  refine frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_ite (frame_pure _ _) ?_
  exact frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_bind (frame_rawLoadU64 _ _) fun _ => frame_pure _ _
theorem frame_pubkeyCopy {quota authority : AccountView}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    FrameWithin (AccountView.dataPtr quota)
      (pubkeyCopy (AccountView.dataPtr quota + authorityOffset) (AccountView.keyPtr authority)) := by
  unfold pubkeyCopy
  have h8 : (AccountView.dataPtr quota + authorityOffset) = AccountView.dataPtr quota + 8 := rfl
  rw [h8]
  refine frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_bind (frame_rawStoreU64_within fits (by decide) _) fun _ =>
    frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_bind ?_ fun _ =>
    frame_bind (frame_rawLoadU64 _ _) fun _ =>
    frame_bind ?_ fun _ =>
    frame_bind (frame_rawLoadU64 _ _) fun _ => ?_
  · have : AccountView.dataPtr quota + 8 + 8 = AccountView.dataPtr quota + 16 := by
      rw [UInt64.add_assoc]; congr 1
    rw [this]
    exact frame_rawStoreU64_within fits (by decide) _
  · have : AccountView.dataPtr quota + 8 + 16 = AccountView.dataPtr quota + 24 := by
      rw [UInt64.add_assoc]; congr 1
    rw [this]
    exact frame_rawStoreU64_within fits (by decide) _
  · have : AccountView.dataPtr quota + 8 + 24 = AccountView.dataPtr quota + 32 := by
      rw [UInt64.add_assoc]; congr 1
    rw [this]
    exact frame_rawStoreU64_within fits (by decide) _
theorem frame_initializeQuota {quota authority : AccountView} (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    FrameWithin (AccountView.dataPtr quota) (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine frame_bind (frame_requireSigner _ _ _) fun _ =>
    frame_bind (frame_readDataU64 _ _ _) fun _ =>
    frame_bind (frame_require _ _ _) fun _ =>
    frame_bind (frame_require _ _ _) fun _ =>
    frame_bind (frame_pubkeyCopy fits) fun _ =>
    frame_bind (frame_writeDataU64 fits (by decide) _) fun _ =>
    frame_bind (frame_writeDataU64 fits (by decide) _) fun _ =>
    frame_bind (frame_writeDataU64 fits (by decide) _) fun _ =>
    frame_bind (frame_writeDataU64 fits (by decide) _) fun _ =>
    frame_writeDataU64 fits (by decide) _
theorem frame_reserve (base : UInt64) (budget perRequest reserved expected sequence amount : UInt64) :
    FrameWithin base (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  refine frame_ite (frame_fail _ _) ?_
  refine frame_ite (frame_fail _ _) ?_
  refine frame_ite (frame_fail _ _) ?_
  exact frame_ite (frame_fail _ _) (frame_pure _ _)
theorem frame_reserveQuota {quota authority : AccountView} (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    FrameWithin (AccountView.dataPtr quota) (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine frame_bind (frame_readDataU64 _ _ _) fun _ =>
    frame_bind (frame_require _ _ _) fun _ =>
    frame_bind (frame_requireKeyEq _ _ _ _) fun _ =>
    frame_bind (frame_readDataU64 _ _ _) fun _ =>
    frame_bind (frame_readDataU64 _ _ _) fun _ =>
    frame_bind (frame_readDataU64 _ _ _) fun _ =>
    frame_bind (frame_readDataU64 _ _ _) fun _ =>
    frame_bind (frame_reserve _ _ _ _ _ _ _) fun _ =>
    frame_bind (frame_writeDataU64 fits (by decide) _) fun _ =>
    frame_writeDataU64 fits (by decide) _


theorem parse2_first (input : Ptr) (state : SvmState)
    (r : AccountView × AccountView × ByteSlice × Ptr) (s' : SvmState)
    (h : Input.parse2 input state = .ok r s') :
    r.1 = Input.firstAccount input ∧ s' = state := by
  unfold Input.parse2 Input.numAccounts at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff] at h
  rcases h with ⟨n, s1, ⟨hn, hs1⟩, u0, s2, ⟨hreq, hs2⟩, hrest⟩
  rw [hs2, hs1] at hrest
  rcases hrest with ⟨acc1, s3, hacc1, hrest⟩
  have hs3 : s3 = state := PureM.nextCursor _ state acc1 s3 hacc1
  rw [hs3] at hrest
  rcases hrest with ⟨after1, s4, hafter1, hrest⟩
  have hs4 : s4 = state := PureM.nextCursor _ state after1 s4 hafter1
  rw [hs4] at hrest
  rcases hrest with ⟨after, s5, hskip, hrest⟩
  have hs5 : s5 = state := PureM.skipAccounts _ _ state after s5 hskip
  rw [hs5] at hrest
  simp only [pure_ok_iff] at hrest
  rcases hrest with ⟨ixLen, s6, ⟨hix, hs6⟩, hr, hs'⟩
  exact ⟨by rw [hr], hs'.trans hs6⟩

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have h : entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases he : entrypoint input state with
    | ok u s' =>
      cases u
      rw [he] at accepted
      cases accepted
      rfl
    | err code s' =>
      rw [he] at accepted
      have hcode : code = 0 := congrArg Prod.fst accepted
      exact absurd hcode (errNZ_entrypoint input state code s' he)
  unfold entrypoint at h
  simp only [bind_ok_iff, Input.numAccounts, rawLoadU64_ok_iff, require_ok_iff,
    AccountView.dataLen, loadU64_ok_iff] at h
  rcases h with ⟨count, s1, ⟨hcountEq, hs1⟩, u0, s2, ⟨hcount2, hs2⟩, r, s3, hparse, hrest⟩
  rw [hs2, hs1] at hparse
  have hcount : state.readU64 input = 2 := by
    have hc : count = 2 := beq_iff_eq.mp hcount2
    rw [← hcountEq, hc]
  obtain ⟨hr1, hs3⟩ := parse2_first input state r s3 hparse
  rw [hs3] at hrest
  rcases hrest with ⟨u1, s4, ⟨hixlen, hs4⟩, u2, s5, hnondupQ, u3, s6, hnondupA,
    u4, s7, hwritable, u5, s8, hsign, u6, s9, howner, size, s10, ⟨hsizeEq, hs10⟩, hrest⟩
  have hs5 : s5 = state := by
    rw [hs4] at hnondupQ
    exact ((AccountView.requireNonDup_ok_iff r.1 _ state s5).mp hnondupQ).2
  have hs6 : s6 = state := by
    rw [hs5] at hnondupA
    exact ((AccountView.requireNonDup_ok_iff r.2.1 _ state s6).mp hnondupA).2
  have hs7 : s7 = state := by
    rw [hs6] at hwritable
    exact PureM.requireWritable r.1 _ state u4 s7 hwritable
  have hs8 : s8 = state := by
    rw [hs7] at hsign
    exact PureM.requireSigner r.2.1 _ state u5 s8 hsign
  have hs9 : s9 = state := by
    rw [hs8] at howner
    exact ((requireKeyEq_ok_iff r.1.ownerPtr r.2.2.2 _ state s9).mp howner).2
  rw [hs10, hs9] at hrest
  rcases hrest with ⟨u7, s11, ⟨hsizeReq, hs11⟩, operation, s12, ⟨hopEq, hs12⟩,
    first, s13, ⟨hfirstEq, hs13⟩, secondVal, s14, ⟨hsecondEq, hs14⟩, hdispatch⟩
  rw [hs14, hs13, hs12, hs11] at hdispatch
  have hfits : (AccountView.dataPtr r.1).toNat + 72 ≤ 2 ^ 64 := by
    rw [hr1]; exact fits
  have houtside : addr.toNat < (AccountView.dataPtr r.1).toNat ∨
      (AccountView.dataPtr r.1).toNat + 72 ≤ addr.toNat := by
    rw [hr1]; exact outside
  by_cases h1 : (operation == 1) = true
  · simp only [h1, ↓reduceIte] at hdispatch
    exact frame_initializeQuota first secondVal hfits state () result hdispatch addr houtside
  · by_cases h2 : (operation == 2) = true
    · simp [h1, h2] at hdispatch
      exact frame_reserveQuota first secondVal hfits state () result hdispatch addr houtside
    · simp [h1, h2, SolanaM.fail] at hdispatch
