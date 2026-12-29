/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.RecompressionScans

/-!
# Chronological interpretation of recompression

Suppose each entry of a compression table has length at least two and uses only
symbols defined before the scan. Appending the table then preserves the old
expansions and assigns each new symbol the old decoding of its table entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted

def Alphabet {α V : Type*} [DecidableEq α] (e : WordEq (Letter α) V) :
    Finset (Letter α) :=
  ((e.lhs ++ e.rhs).filterMap (Sum.elim some (fun _ => none))).toFinset

noncomputable def PairTable {α : Type*} (L R : Finset (Letter α)) : List (List (Letter α)) :=
  L.toList.flatMap (fun a => R.toList.map (fun b => [a, b]))

noncomputable def Pairs {α V : Type*} [DecidableEq α] [DecidableEq V]
    (L R : Finset (Letter α)) (s : State α V) : State α V :=
  Compress s (PairTable L R)
    (fun w => PairScan (PairTable L R) s.rules.length w.length w)

noncomputable def Round {α V : Type*} [DecidableEq α] [DecidableEq V]
    (Γ L : Finset (Letter α)) (s : State α V) : State α V :=
  Pairs L (Γ \ L) (Pop L (Γ \ L) s)

variable {α V : Type*} {rs tab : List (List (Letter α))} {k : ℕ}

private def Prior (n : ℕ) (w : List (Letter α)) : Prop := ∀ a ∈ w, Earlier n a

private def PriorWord (n : ℕ) (w : List (Letter α ⊕ V)) : Prop :=
  ∀ a, Sum.inl a ∈ w → Earlier n a

private def TableValid (n : ℕ) (t : List (List (Letter α))) : Prop :=
  ∀ r ∈ t, 2 ≤ r.length ∧ Prior n r

/-- A letter available at rule count `m` remains available at any rule count `n ≥ m`. -/
theorem Earlier.mono {a : Letter α} {m n : ℕ} (h : Earlier m a) (hle : m ≤ n) :
    Earlier n a := by
  cases a with
  | inl => trivial
  | inr => exact lt_of_lt_of_le h hle

private theorem expansions_snoc (rs : List (List (Letter α))) (r : List (Letter α)) :
    Expansions (rs ++ [r]) = Expansions rs ++ [Decode rs r] := by
  unfold Expansions
  rw [List.foldl_append]
  rfl

private theorem length_expansions (rs : List (List (Letter α))) :
    (Expansions rs).length = rs.length := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih => simp [expansions_snoc, ih]

private theorem decode_append (rs : List (List (Letter α))) (u w : List (Letter α)) :
    Decode rs (u ++ w) = Decode rs u ++ Decode rs w := List.flatMap_append

private theorem decode_old {w : List (Letter α)} (hw : Prior rs.length w)
    (he : Expansions rs <+: Expansions (rs ++ tab)) :
    Decode (rs ++ tab) w = Decode rs w := by
  apply List.flatMap_congr
  intro a ha
  cases a with
  | inl => rfl
  | inr i =>
    have hi : i < (Expansions rs).length := by rw [length_expansions]; exact hw _ ha
    obtain ⟨t, ht⟩ := he
    simp only [Sum.elim_inr, ← ht, List.getElem?_append_left hi]

private theorem expansions_append (h : TableValid rs.length tab) :
    Expansions (rs ++ tab) = Expansions rs ++ tab.map (Decode rs) := by
  induction tab using List.reverseRecOn with
  | nil => simp
  | append_singleton tab r ih =>
    have he := ih fun s hs => h s (List.mem_append_left _ hs)
    have hr := (h r (by simp)).2
    rw [← List.append_assoc, expansions_snoc,
      decode_old hr (by rw [he]; exact List.prefix_append _ _),
      he, List.map_append, List.append_assoc, List.map_singleton]

private theorem decode_fresh (h : TableValid rs.length tab) {i : ℕ} {r : List (Letter α)}
    (hi : tab[i]? = some r) :
    Decode (rs ++ tab) [.inr (rs.length + i)] = Decode rs r := by
  have hl : (Expansions rs).length ≤ rs.length + i := by simp [length_expansions]
  simp only [Decode, List.flatMap_singleton, Sum.elim_inr, expansions_append h,
    List.getElem?_append_right hl, length_expansions, Nat.add_sub_cancel_left,
    List.getElem?_map, hi, Option.map_some, Option.getD_some]

private theorem Scanned.prior {u w : List (Letter α ⊕ V)} (h : Scanned tab k u w)
    (hu : PriorWord k u) : PriorWord (k + tab.length) w := by
  induction h with
  | nil => intro a ha; contradiction
  | @copy x u w _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ha
    · exact (hu a (List.mem_cons.mpr (.inl he))).mono (Nat.le_add_right _ _)
    · exact ih (fun b hb => hu b (List.mem_cons_of_mem x hb)) a ha
  | @hit i r u w hi _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ha
    · rw [Sum.inl.inj he]
      exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp hi).choose k
    · exact ih (fun b hb => hu b (List.mem_append_right _ hb)) a ha

private theorem Scanned.decode {u w : List (Letter α ⊕ V)}
    (h : Scanned tab rs.length u w) (ht : TableValid rs.length tab)
    (hu : PriorWord rs.length u) :
    Decode (rs ++ tab) (w.filterMap (Sum.elim some (fun _ => none))) =
      Decode rs (u.filterMap (Sum.elim some (fun _ => none))) := by
  induction h with
  | nil => rfl
  | @copy x u w _ ih =>
    have he := ih fun b hb => hu b (List.mem_cons_of_mem x hb)
    cases x with
    | inr => exact he
    | inl a =>
      have ha : Prior rs.length [a] := by
        intro b hb
        exact hu b (by simp [List.mem_singleton.mp hb])
      have hp : Expansions rs <+: Expansions (rs ++ tab) := by
        rw [expansions_append ht]
        exact List.prefix_append _ _
      simp only [List.filterMap_cons, Sum.elim_inl]
      rw [← List.singleton_append, ← List.singleton_append (x := a)
        (l := u.filterMap _), decode_append, decode_append, decode_old ha hp, he]
  | @hit i r u w hi _ ih =>
    have he := ih fun b hb => hu b (List.mem_append_right _ hb)
    have hr : ((r.map Sum.inl : List (Letter α ⊕ V)).filterMap
        (Sum.elim some (fun _ => none))) = r := by simp
    rw [List.filterMap_append, hr, decode_append, ← he]
    exact (decode_append _ [_] _).trans (congrArg (· ++ _) (decode_fresh ht hi))

private theorem prior_letters {xs : List (Letter α)} (h : Prior k xs) :
    PriorWord (V := V) k (xs.map Sum.inl) := by
  intro a ha
  exact h a (by simpa using ha)

private theorem prior_scan {xs : List (Letter α)} {f : List (Letter α ⊕ V) → List (Letter α ⊕ V)}
    (hf : ∀ u, Scanned tab k u (f u)) (h : Prior k xs) :
    Prior (k + tab.length) (scanLetters f xs) := by
  intro a ha
  have hm : Sum.inl (β := V) a ∈ (scanLetters f xs).map Sum.inl := List.mem_map_of_mem ha
  unfold scanLetters at hm
  rw [(hf _).letters] at hm
  exact (hf _).prior (prior_letters h) a hm

private theorem prior_eval (s : State α V) (h : Valid s) :
    Prior s.rules.length (evalWord s.subst s.equation.lhs) := by
  intro a ha
  obtain ⟨b | v, hx, he⟩ := List.mem_flatMap.mp ha
  · have hab : a = b := List.mem_singleton.mp he
    subst b
    exact h.2.1 _ (List.mem_append_left _ hx)
  · exact h.2.2.1 v a he

private theorem rules_append (s : State α V) (h : Valid s) (ht : TableValid s.rules.length tab)
    (i : ℕ) (r : List (Letter α)) (hi : (s.rules ++ tab)[i]? = some r) :
    2 ≤ r.length ∧ ∀ a ∈ r, Earlier i a := by
  by_cases hl : i < s.rules.length
  · rw [List.getElem?_append_left hl] at hi
    exact h.2.2.2 i r hi
  · have he := Nat.le_of_not_lt hl
    rw [List.getElem?_append_right he] at hi
    obtain ⟨hr, hp⟩ := ht r (List.mem_of_getElem? hi)
    exact ⟨hr, fun a ha => (hp a ha).mono he⟩

private theorem compress_effect (s : State α V) (h : Valid s)
    (ht : TableValid s.rules.length tab) {f : List (Letter α ⊕ V) → List (Letter α ⊕ V)}
    (hf : ∀ u, Scanned tab s.rules.length u (f u))
    (he : ∀ w ∈ [s.equation.lhs, s.equation.rhs],
      evalWord (Compress s tab f).subst (f w) = scanLetters f (evalWord s.subst w)) :
    let t := Compress s tab f
    Valid t ∧ Decode t.rules (evalWord t.subst t.equation.lhs) =
      Decode s.rules (evalWord s.subst s.equation.lhs) := by
  have hl := he _ (List.mem_cons_self ..)
  have hr := he s.equation.rhs (by simp)
  have hs : (Compress s tab f).equation.Satisfies (Compress s tab f).subst :=
    hl.trans ((congrArg (scanLetters f) h.1.1).trans hr.symm)
  have hm (v : V) : (Compress s tab f).subst v ≠ [] ↔ s.subst v ≠ [] := by
    have heq := (hf ((s.subst v).map Sum.inl)).nil_iff (fun r hr => (ht r hr).1)
    rw [← (hf _).letters, List.map_eq_nil_iff, List.map_eq_nil_iff] at heq
    exact not_congr heq
  refine ⟨⟨⟨hs, ?_⟩, ?_, ?_, rules_append s h ht⟩, ?_⟩
  · intro v
    rw [hm, h.1.2 v]
    unfold WordEq.Occurs
    simp only [Compress, List.mem_append, (hf _).mem_var]
  · intro a ha
    change Earlier (s.rules ++ tab).length a
    rw [List.length_append]
    rcases List.mem_append.mp ha with he | he
    · exact (hf s.equation.lhs).prior (fun b hb => h.2.1 b (List.mem_append_left _ hb)) a he
    · exact (hf s.equation.rhs).prior (fun b hb => h.2.1 b (List.mem_append_right _ hb)) a he
  · intro v a ha
    change Earlier (s.rules ++ tab).length a
    rw [List.length_append]
    exact prior_scan hf (h.2.2.1 v) a ha
  · change Decode (s.rules ++ tab) (evalWord (Compress s tab f).subst (f s.equation.lhs)) = _
    rw [hl]
    have hd := (hf _).decode ht (prior_letters (prior_eval s h))
    simpa only [scanLetters, List.filterMap_map, Function.comp_def, Sum.elim_inl,
      List.filterMap_some] using hd

private theorem fresh_index (s : State α V) (h : Valid s) (i : ℕ) :
    Fresh s.equation (.inr (s.rules.length + i)) :=
  fun ha => Nat.not_lt_of_ge (Nat.le_add_right _ i) (h.2.1 _ ha)

private theorem var_present (s : State α V) (h : Valid s) (w : List (Letter α ⊕ V))
    (hw : w ∈ [s.equation.lhs, s.equation.rhs]) (v : V) (hv : Sum.inr v ∈ w) :
    s.subst v ≠ [] := by
  apply (h.1.2 v).mpr
  rcases List.mem_cons.mp hw with rfl | hw
  · exact List.mem_append_left _ hv
  · rw [List.mem_singleton.mp hw] at hv
    exact List.mem_append_right _ hv

private theorem no_crossing_side (s : State α V) (w : List (Letter α ⊕ V))
    (hw : w ∈ [s.equation.lhs, s.equation.rhs]) (a b : Letter α)
    (hc : ¬ CrossingFactor s.equation s.subst [a, b]) :
    ¬ ∃ p, Crossing s.subst w [a, b] p := by
  rintro ⟨p, h⟩
  apply hc
  rcases List.mem_cons.mp hw with rfl | hw
  · exact ⟨p, .inl h⟩
  · rw [List.mem_singleton.mp hw] at h
    exact ⟨p, .inr h⟩

variable [DecidableEq α] [DecidableEq V]

private theorem pair_compression (s : State α V) (hs : Valid s)
    (ht : ∀ r ∈ tab, ∃ a b, r = [a, b] ∧ Earlier s.rules.length a ∧
      Earlier s.rules.length b ∧ ¬ CrossingFactor s.equation s.subst [a, b]) :
    let f := fun w : List (Letter α ⊕ V) => PairScan tab s.rules.length w.length w
    let t := Compress s tab f
    (Valid t ∧ Decode t.rules (evalWord t.subst t.equation.lhs) =
      Decode s.rules (evalWord s.subst s.equation.lhs)) ∧
    ∀ w ∈ [s.equation.lhs, s.equation.rhs],
      evalWord t.subst (f w) = scanLetters f (evalWord s.subst w) := by
  have hp : ∀ r ∈ tab, ∃ a b, r = [a, b] := by
    intro r hr
    obtain ⟨a, b, he, _⟩ := ht r hr
    exact ⟨a, b, he⟩
  have hvalid : TableValid s.rules.length tab := by
    intro r hr
    obtain ⟨a, b, rfl, ha, hb, _⟩ := ht r hr
    exact ⟨le_rfl, by simpa [Prior] using And.intro ha hb⟩
  obtain ⟨hf, he⟩ := pair_scan_spec (V := V) tab s.rules.length hp
  have hc (w) (hw : w ∈ [s.equation.lhs, s.equation.rhs]) :=
    he s.subst w (var_present s hs w hw) (by
      intro a b hab
      obtain ⟨x, y, hxy, _, _, hn⟩ := ht [a, b] hab
      apply no_crossing_side s w hw
      rw [hxy]
      exact hn)
  exact ⟨compress_effect s hs hvalid hf hc, hc⟩

/-- In a valid state, let `a` and `b` be distinct letters already defined at the current
rule count. If the pair `[a, b]` does not cross, its replacement index is fresh in the
equation, compression preserves validity, and evaluation commutes with replacement on
both sides. -/
theorem single_pair_effect (s : State α V) (a b : Letter α) (hs : Valid s)
    (ha : Earlier s.rules.length a) (hb : Earlier s.rules.length b) (hne : a ≠ b)
    (hc : ¬ CrossingPair s.equation s.subst a b) :
    Fresh s.equation (Sum.inr s.rules.length) ∧ Valid (PairComp a b s) ∧
      ∀ w ∈ [s.equation.lhs, s.equation.rhs],
        evalWord (PairComp a b s).subst (PairScan [[a, b]] s.rules.length w.length w) =
        scanLetters (V := V) (fun u => PairScan [[a, b]] s.rules.length u.length u)
          (evalWord s.subst w) := by
  obtain ⟨⟨hv, _⟩, he⟩ := pair_compression (tab := [[a, b]]) s hs
    (fun _ hr => ⟨a, b, List.mem_singleton.mp hr, ha, hb, fun h => hc ⟨hne, h⟩⟩)
  exact ⟨fresh_index s hs 0, hv, he⟩

private theorem block_key (w : List (Letter α ⊕ V)) (n : ℕ) (a : Letter α) (m : ℕ)
    (h : (a, m) ∈ BlockKeys n w) : 2 ≤ m ∧ Sum.inl a ∈ w := by
  induction n generalizing w with
  | zero => simp [BlockKeys] at h
  | succ n ih =>
    match w with
    | [] => simp [BlockKeys] at h
    | .inr v :: xs =>
      obtain ⟨hl, ha⟩ := ih xs h
      exact ⟨hl, List.mem_cons_of_mem _ ha⟩
    | .inl c :: xs =>
      rw [BlockKeys] at h
      rcases List.mem_append.mp h with he | he
      · split at he
        · contradiction
        next hn =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp he)
          have hl := List.length_pos_iff.mpr (mt List.isEmpty_iff.mpr hn)
          exact ⟨Nat.succ_le_succ hl, List.mem_cons_self ..⟩
      · obtain ⟨hl, ha⟩ := ih _ he
        exact ⟨hl, List.mem_cons_of_mem _ (List.mem_of_mem_drop ha)⟩

private theorem keys_valid [Fintype V] (s : State α V) (hs : Valid s) :
    TableValid s.rules.length ((Keys s).map fun r => List.replicate r.2 r.1) := by
  intro r hr
  obtain ⟨⟨a, m⟩, hk, rfl⟩ := List.mem_map.mp hr
  have he : 2 ≤ m ∧ Earlier s.rules.length a := by
    rw [Keys, List.mem_dedup, List.mem_append, List.mem_append] at hk
    rcases hk with (h | h) | h
    · obtain ⟨hl, ha⟩ := block_key _ _ a m h
      exact ⟨hl, hs.2.1 _ (List.mem_append_left _ ha)⟩
    · obtain ⟨hl, ha⟩ := block_key _ _ a m h
      exact ⟨hl, hs.2.1 _ (List.mem_append_right _ ha)⟩
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
      obtain ⟨hl, ha⟩ := block_key _ _ a m hv
      exact ⟨hl, hs.2.2.1 v a (by simpa using ha)⟩
  exact ⟨by simpa using he.1, fun b hb => (List.mem_replicate.mp hb).2.symm ▸ he.2⟩

/-- In a valid state with no crossing occurrence of two equal letters, maximal block compression
preserves validity and the decoded left-hand side. Each replacement index is fresh in
the original equation, and compression commutes with evaluation on both sides. -/
theorem block_effect [Fintype V] (s : State α V) (hs : Valid s)
    (hc : ∀ a, ¬ CrossingBlock s.equation s.subst a) :
    (Valid (BlockComp s) ∧
      (∀ i, i < (Keys s).length → Fresh s.equation (Sum.inr (s.rules.length + i))) ∧
      ∀ w ∈ [s.equation.lhs, s.equation.rhs],
        evalWord (BlockComp s).subst (BlockScan (Keys s) s.rules.length w.length w) =
        scanLetters (V := V) (fun u => BlockScan (Keys s) s.rules.length u.length u)
          (evalWord s.subst w)) ∧
    Decode (BlockComp s).rules (evalWord (BlockComp s).subst (BlockComp s).equation.lhs) =
      Decode s.rules (evalWord s.subst s.equation.lhs) := by
  obtain ⟨hf, he⟩ := block_scan_spec (V := V) (Keys s) s.rules.length
  have hw (w) (h : w ∈ [s.equation.lhs, s.equation.rhs]) :=
    he s.subst w (var_present s hs w h) (fun a => no_crossing_side s w h a a (hc a))
  obtain ⟨hv, hd⟩ := compress_effect s hs (keys_valid s hs) hf hw
  exact ⟨⟨hv, fun i _ => fresh_index s hs i, hw⟩, hd⟩

/-- Start from a valid state with `L ⊆ Γ` and every letter of `Γ` already defined at the
current rule count. A round preserves validity and the decoded left-hand side, and the
rule count cannot decrease. The alphabet `Γ` may come from an earlier round. -/
theorem round_effect (s : State α V) (Γ L : Finset (Letter α)) (hs : Valid s)
    (hΓ : ∀ a ∈ Γ, Earlier s.rules.length a) (hL : L ⊆ Γ) :
    let t := Round Γ L s
    Valid t ∧ s.rules.length ≤ t.rules.length ∧
      Decode t.rules (evalWord t.subst t.equation.lhs) =
        Decode s.rules (evalWord s.subst s.equation.lhs) := by
  let R := Γ \ L
  let p := Pop L R s
  have hd : Disjoint L R := Finset.disjoint_sdiff
  obtain ⟨⟨hp, hc⟩, he⟩ := pop_effect s L R hs hd
  have ht (r) (hr : r ∈ PairTable L R) :
      ∃ a b, r = [a, b] ∧ Earlier p.rules.length a ∧ Earlier p.rules.length b ∧
        ¬ CrossingFactor p.equation p.subst [a, b] := by
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    have hal := Finset.mem_toList.mp ha
    have hbr := Finset.mem_toList.mp hb
    refine ⟨a, b, rfl, hΓ a (hL hal), hΓ b (Finset.mem_sdiff.mp hbr).1, ?_⟩
    exact fun h => hc a hal b hbr ⟨fun e => Finset.disjoint_left.mp hd hal (e.symm ▸ hbr), h⟩
  obtain ⟨⟨hv, hdec⟩, _⟩ := pair_compression p hp ht
  refine ⟨hv, ?_, hdec.trans (congrArg (Decode s.rules) he)⟩
  change s.rules.length ≤ (s.rules ++ PairTable L R).length
  simp

end Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted
