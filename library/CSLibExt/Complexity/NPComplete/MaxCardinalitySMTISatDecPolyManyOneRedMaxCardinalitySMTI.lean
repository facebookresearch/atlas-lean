/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaxCardinalitySMTIDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine

/-!
# SAT reduces to MAX CARDINALITY SMTI

SAT reduces to MAX CARDINALITY SMTI through 3-coloring and a sixteen-person gadget
(eight participants on each side per vertex).
The theorem `satDec_polyManyOneRed_maxCardinalitySMTI` constructs a polynomial-time map
preserving the SAT decision on every bit string.

-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCardinalitySMTI

open scoped BigOperators

private def LocalPair (a b : ℕ) : Prop :=
  (a < 3 ∧ (b = a ∨ b = a + 3)) ∨
    (3 ≤ a ∧ a < 6 ∧ (b + 3 = a ∨ b = 6)) ∨
    (a = 6 ∧ 3 ≤ b ∧ b < 6) ∨ (a = 7 ∧ b = 7)

private def state (c : Fin 3) (a : Fin 8) : Fin 8 :=
  if ha : a.val < 3 then
    if a.val = c.val then a else ⟨a.val + 3, by omega⟩
  else if a.val < 6 then
    if a.val = c.val + 3 then 6 else ⟨a.val - 3, by omega⟩
  else if a = 6 then ⟨c.val + 3, by omega⟩ else 7

private theorem state_involutive (c : Fin 3) : Function.Involutive (state c) := by
  intro a
  fin_cases c <;> fin_cases a <;> rfl

private theorem state_allowed (c : Fin 3) (a : Fin 8) : LocalPair a (state c a) := by
  fin_cases c <;> fin_cases a <;> unfold LocalPair <;> decide

private theorem local_permutation (f : Fin 8 → Fin 8) (hi : Function.Injective f)
    (hp : ∀ a : Fin 8, LocalPair a (f a)) : ∃ c : Fin 3, f = state c := by
  have h6 := hp 6
  simp only [LocalPair] at h6
  have h6lo : 3 ≤ (f 6).val := by omega
  have h6hi : (f 6).val < 6 := by omega
  let c : Fin 3 := ⟨(f 6).val - 3, by omega⟩
  have hc : (f 6).val = c.val + 3 := by dsimp [c]; omega
  have hcp := hp ⟨c.val, by omega⟩
  have hn : f ⟨c.val, by omega⟩ ≠ f 6 := fun h => by
    have h' := congrArg Fin.val (hi h)
    dsimp at h'
    omega
  have hself : (f ⟨c.val, by omega⟩).val = c.val := by
    simp only [LocalPair] at hcp
    have hc' := c.isLt
    have hn' : (f ⟨c.val, by omega⟩).val ≠ (f 6).val := fun h => hn (Fin.ext h)
    omega
  have hd := hp ⟨c.val + 3, by omega⟩
  have hn' : (f ⟨c.val + 3, by omega⟩).val ≠ c.val := by
    intro h
    have h' := congrArg Fin.val (hi (Fin.ext (h.trans hself.symm)))
    dsimp only at h'
    omega
  have hstar : (f ⟨c.val + 3, by omega⟩).val = 6 := by
    simp only [LocalPair] at hd
    have hc' := c.isLt
    omega
  refine ⟨c, funext fun a => Fin.ext ?_⟩
  have ha := a.isLt
  have hc' := c.isLt
  have hpa := hp a
  simp only [LocalPair] at hpa
  have ne6 (b : Fin 8) : b.val ≠ c.val + 3 → (f b).val ≠ 6 := by
    intro h h'
    exact h (congrArg Fin.val (hi (Fin.ext (h'.trans hstar.symm))))
  have eq6 : a.val = 6 → (f a).val = c.val + 3 := by
    intro h
    exact (congrArg Fin.val (congrArg f (Fin.ext h))).trans hc
  have eqc : a.val = c.val → (f a).val = c.val := by
    intro h
    exact (congrArg Fin.val (congrArg f (Fin.ext h))).trans hself
  have eqd : a.val = c.val + 3 → (f a).val = 6 := by
    intro h
    exact (congrArg Fin.val (congrArg f (Fin.ext h))).trans hstar
  have primary (h : a.val < 3) (h' : a.val ≠ c.val) : (f a).val = a.val + 3 := by
    let d : Fin 8 := ⟨a.val + 3, by omega⟩
    have hpd : LocalPair (a.val + 3) (f d).val := hp d
    simp only [LocalPair] at hpd
    have hd6 : (f d).val ≠ 6 := ne6 d (by dsimp [d]; omega)
    have hda : (f d).val = a.val := by omega
    have hna : (f a).val ≠ a.val := by
      intro he
      have he' := congrArg Fin.val (hi (Fin.ext (he.trans hda.symm)))
      dsimp [d] at he'
      omega
    omega
  simp only [state, Fin.ext_iff]
  split_ifs <;> grind

private theorem perfect_partner {i : MaxCardinalitySMTIInstance}
    {M : Finset (Fin i.1 × Fin i.1)} (hm : IsMatching i M) (hs : i.1 ≤ M.card) :
    ∃ f : Fin i.1 → Fin i.1, Function.Bijective f ∧ ∀ m, (m, f m) ∈ M := by
  have full : M.image Prod.fst = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hm.2.1 p hp q hq h)]
    simpa using hs
  have cover (m : Fin i.1) : ∃ w, (m, w) ∈ M := by
    have h : m ∈ M.image Prod.fst := by rw [full]; exact Finset.mem_univ _
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
    exact ⟨p.2, he ▸ hp⟩
  choose f hf using cover
  have hi : Function.Injective f := by
    intro m m' h
    exact congrArg Prod.fst (hm.2.2 (m, f m) (hf m) (m', f m') (hf m') h)
  exact ⟨f, ⟨hi, Finite.surjective_of_injective hi⟩, hf⟩

private theorem no_increasing_permutation {n : ℕ} (f : Fin n → Fin n)
    (hf : Function.Bijective f) (r : Fin n → ℕ) (hle : ∀ m, r m ≤ r (f m)) :
    ∀ m, r m = r (f m) := by
  have hsum : ∑ m, r (f m) = ∑ m, r m := (Equiv.ofBijective f hf).sum_comp r
  intro m
  by_contra h
  have hm := hle m
  have hlt := Finset.sum_lt_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) => hle k)
    ⟨m, Finset.mem_univ _, by omega⟩
  omega

private def preference (o : ℕ) (a : Fin 8) (xs : List ℕ) : List (List ℕ) :=
  if a.val < 3 then [[o + a.val + 3], xs, [o + a.val]]
  else if a.val < 6 then [[o + (a.val - 3), o + 6]]
  else if a = 6 then [[o + 3, o + 4, o + 5]] else [[o + 7]]

private theorem preference_local (o : ℕ) (a b : Fin 8) (xs : List ℕ)
    (hx : ∀ k : Fin 8, o + k.val ∉ xs) :
    Acceptable (preference o a xs) (o + b.val) ↔ LocalPair a b := by
  have ha := a.isLt
  have hb := b.isLt
  have hn := hx b
  simp only [preference, Fin.ext_iff]
  split_ifs <;> simp [Acceptable, LocalPair, hn] <;> omega

private theorem preference_range (o : ℕ) (a : Fin 8) (xs : List ℕ) (p : ℕ)
    (hp : Acceptable (preference o a xs) p) :
    (o ≤ p ∧ p < o + 8) ∨ (a.val < 3 ∧ p ∈ xs) := by
  have ha := a.isLt
  by_cases h3 : a.val < 3
  · have hp' : p = o + a.val + 3 ∨ p ∈ xs ∨ p = o + a.val := by
      simpa [preference, h3, Acceptable] using hp
    rcases hp' with rfl | hp' | rfl
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨h3, hp'⟩
    · exact .inl ⟨by omega, by omega⟩
  · simp only [preference, h3, ↓reduceIte] at hp
    split_ifs at hp <;> simp [Acceptable] at hp <;> omega

private theorem preference_strict_state (o : ℕ) (a : Fin 8) (xs : List ℕ) (c : Fin 3)
    (hx : ∀ k : Fin 8, o + k.val ∉ xs) (p : ℕ) :
    StrictlyPrefers (preference o a xs) p (o + (state c a).val) ↔
      a.val = c.val ∧ (p = o + a.val + 3 ∨ p ∈ xs) := by
  have h0 : o ∉ xs := by simpa using hx 0
  have h1 : o + 1 ∉ xs := hx 1
  have h2 : o + 2 ∉ xs := hx 2
  fin_cases c <;> fin_cases a <;>
    simp [preference, state, StrictlyPrefers, Acceptable, tieIndex, List.findIdx_cons,
      Nat.add_assoc] <;>
    split_ifs <;> simp_all

private abbrev person {n : ℕ} (u : Fin n) (a : Fin 8) : Fin (n * 8) :=
  finProdFinEquiv (u, a)

private def row {n : ℕ} (m : Fin (n * 8)) : Fin n := finProdFinEquiv.symm m |>.1

private def port {n : ℕ} (m : Fin (n * 8)) : Fin 8 := finProdFinEquiv.symm m |>.2

private theorem person_val {n : ℕ} (u : Fin n) (a : Fin 8) :
    (person u a).val = 8 * u.val + a.val := by
  simp [person, finProdFinEquiv_apply_val, Nat.add_comm]

private theorem row_person {n : ℕ} (u : Fin n) (a : Fin 8) : row (person u a) = u := by
  simp [row, person]

private theorem port_person {n : ℕ} (u : Fin n) (a : Fin 8) : port (person u a) = a := by
  simp [port, person]

private theorem person_row_port {n : ℕ} (m : Fin (n * 8)) :
    person (row m) (port m) = m := by
  exact finProdFinEquiv.apply_symm_apply m

private abbrev Edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

private def neighbors (n : ℕ) (es : List (ℕ × ℕ)) (male : Bool) (u a : ℕ) : List ℕ :=
  ((List.range n).filter fun v =>
    (if male then u < v else v < u) ∧ Edge es u v).map fun v => 8 * v + a

private theorem neighbors_mem {n : ℕ} {es : List (ℕ × ℕ)} {male : Bool}
    {u v : Fin n} {a b : Fin 8} :
    (person v b).val ∈ neighbors n es male u a ↔
      (if male then u < v else v < u) ∧ Edge es u v ∧ a = b := by
  rw [person_val]
  simp only [neighbors, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨w, ⟨hw, hd, he⟩, h⟩
    have ha := a.isLt
    have hb := b.isLt
    have h' : w = v.val ∧ a.val = b.val := by omega
    obtain ⟨rfl, hab⟩ := h'
    exact ⟨hd, he, Fin.ext hab⟩
  · rintro ⟨hd, he, rfl⟩
    exact ⟨v, ⟨v.isLt, hd, he⟩, rfl⟩

private theorem neighbors_outside {n : ℕ} (es : List (ℕ × ℕ)) (male : Bool)
    (u : Fin n) (a : Fin 8) : ∀ b : Fin 8, 8 * u.val + b.val ∉ neighbors n es male u a := by
  intro b hb
  have h : (person u b).val ∈ neighbors n es male u a := by
    simpa only [person_val] using hb
  rw [neighbors_mem] at h
  cases male <;> simpa using h.1

private abbrev marriage (n : ℕ) (es : List (ℕ × ℕ)) : MaxCardinalitySMTIInstance :=
  (n * 8,
    List.ofFn (fun m : Fin (n * 8) => preference (8 * (row m).val) (port m)
      (neighbors n es true (row m) (port m))),
    List.ofFn (fun m : Fin (n * 8) => preference (8 * (row m).val) (port m)
      (neighbors n es false (row m) (port m))), n * 8)

private theorem marriage_man {n : ℕ} (es : List (ℕ × ℕ)) (u : Fin n) (a : Fin 8) :
    manList (marriage n es) (person u a) =
      preference (8 * u.val) a (neighbors n es true u a) := by
  simp only [manList, marriage]
  rw [List.getD_eq_getElem _ _ (by simpa using (person u a).isLt), List.getElem_ofFn]
  change preference (8 * (row (person u a)).val) (port (person u a))
    (neighbors n es true (row (person u a)) (port (person u a))) = _
  rw [row_person, port_person]

private theorem marriage_woman {n : ℕ} (es : List (ℕ × ℕ)) (u : Fin n) (a : Fin 8) :
    womanList (marriage n es) (person u a) =
      preference (8 * u.val) a (neighbors n es false u a) := by
  simp only [womanList, marriage]
  rw [List.getD_eq_getElem _ _ (by simpa using (person u a).isLt), List.getElem_ofFn]
  change preference (8 * (row (person u a)).val) (port (person u a))
    (neighbors n es false (row (person u a)) (port (person u a))) = _
  rw [row_person, port_person]

private theorem marriage_acceptable {n : ℕ} (es : List (ℕ × ℕ))
    (u v : Fin n) (a b : Fin 8) :
    Acceptable (manList (marriage n es) (person u a)) (person v b).val ↔
      (u = v ∧ LocalPair a b) ∨ (u < v ∧ Edge es u v ∧ a = b ∧ a.val < 3) := by
  rw [marriage_man]
  constructor
  · intro hacc
    rcases preference_range _ _ _ _ hacc with h | ⟨ha, h⟩
    · have hu := u.isLt
      have hv := v.isLt
      have hb := b.isLt
      rw [person_val] at h
      have he : u = v := Fin.ext (by omega)
      subst v
      rw [person_val] at hacc
      exact .inl ⟨rfl, (preference_local _ _ _ _ (neighbors_outside es true u a)).mp hacc⟩
    · obtain ⟨huv, he, hab⟩ := neighbors_mem.mp h
      exact .inr ⟨huv, he, hab, ha⟩
  · rintro (⟨rfl, hp⟩ | ⟨huv, he, rfl, ha⟩)
    · rw [person_val]
      exact (preference_local _ _ _ _ (neighbors_outside es true u a)).mpr hp
    · refine ⟨neighbors n es true u a, ?_, neighbors_mem.mpr ⟨huv, he, rfl⟩⟩
      simp [preference, ha]

private theorem marriage_partner {n : ℕ} (es : List (ℕ × ℕ))
    {M : Finset (Fin (n * 8) × Fin (n * 8))} (hm : IsMatching (marriage n es) M)
    (hsize : n * 8 ≤ M.card) :
    ∃ c : Fin n → Fin 3, ∀ u a, (person u a, person u (state (c u) a)) ∈ M := by
  obtain ⟨f, hf, hmem⟩ := perfect_partner hm hsize
  have hp (m : Fin (n * 8)) :
      (row m = row (f m) ∧ LocalPair (port m) (port (f m))) ∨
      (row m < row (f m) ∧ Edge es (row m) (row (f m)) ∧
        port m = port (f m) ∧ (port m).val < 3) := by
    apply (marriage_acceptable es _ _ _ _).mp
    rw [person_row_port (n := n) m, person_row_port (n := n) (f m)]
    exact (hm.1 (m, f m) (hmem m)).1
  have hr := no_increasing_permutation f hf (fun m => (row m).val) (fun m => by
    rcases hp m with h | h
    · exact le_of_eq (congrArg Fin.val h.1)
    · exact h.1.le)
  have hrow (u : Fin n) (a : Fin 8) : row (f (person u a)) = u := by
    apply Fin.ext
    simpa only [row_person] using (hr (person u a)).symm
  let g (u : Fin n) (a : Fin 8) : Fin 8 := port (f (person u a))
  have hout (u : Fin n) (a : Fin 8) : f (person u a) = person u (g u a) := by
    have h := person_row_port (f (person u a))
    rw [hrow] at h
    exact h.symm
  have hg (u : Fin n) : Function.Injective (g u) := by
    intro a b h
    have h' : f (person u a) = f (person u b) := by rw [hout, hout, h]
    exact (Prod.mk.inj (finProdFinEquiv.injective (hf.1 h'))).2
  have hgp (u : Fin n) (a : Fin 8) : LocalPair a (g u a) := by
    have h := (hm.1 (person u a, f (person u a)) (hmem _)).1
    rw [hout, marriage_acceptable] at h
    simpa only [true_and, lt_self_iff_false, false_and, or_false] using h
  have hc (u : Fin n) := local_permutation (g u) (hg u) (hgp u)
  choose c hc using hc
  refine ⟨c, fun u a => ?_⟩
  have h := hmem (person u a)
  rw [hout, hc] at h
  exact h

private def partner {n : ℕ} (c : Fin n → Fin 3) (m : Fin (n * 8)) : Fin (n * 8) :=
  person (row m) (state (c (row m)) (port m))

private theorem partner_person {n : ℕ} (c : Fin n → Fin 3) (u : Fin n) (a : Fin 8) :
    partner c (person u a) = person u (state (c u) a) := by
  simp only [partner, row_person, port_person]

private theorem partner_involutive {n : ℕ} (c : Fin n → Fin 3) :
    Function.Involutive (partner c) := by
  intro m
  obtain ⟨⟨u, a⟩, rfl⟩ := finProdFinEquiv.surjective m
  rw [partner_person, partner_person, state_involutive (c u) a]

private theorem blocks_perfect {i : MaxCardinalitySMTIInstance}
    {M : Finset (Fin i.1 × Fin i.1)} (hm : IsMatching i M)
    (f : Fin i.1 → Fin i.1) (hi : Function.Involutive f) (hf : ∀ m, (m, f m) ∈ M)
    (m w : Fin i.1) :
    Blocks i M m w ↔ StrictlyPrefers (manList i m) w (f m) ∧
      StrictlyPrefers (womanList i w) m (f w) := by
  have hw : (f w, w) ∈ M := by simpa only [hi w] using hf (f w)
  constructor
  · rintro ⟨hm', hw'⟩
    obtain ⟨w', hmw, hp⟩ := hm'.resolve_left (fun h => h.1 (f m) (hf m))
    obtain ⟨m', hwm, hq⟩ := hw'.resolve_left (fun h => h.1 (f w) hw)
    have he := congrArg Prod.snd (hm.2.1 (m, w') hmw (m, f m) (hf m) rfl)
    have he' := congrArg Prod.fst (hm.2.2 (m', w) hwm (f w, w) hw rfl)
    change w' = f m at he
    change m' = f w at he'
    rw [he] at hp
    rw [he'] at hq
    exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩
    exact ⟨.inr ⟨f m, hf m, hp⟩, .inr ⟨f w, hw, hq⟩⟩

private theorem blocks_states {n : ℕ} (es : List (ℕ × ℕ)) (c : Fin n → Fin 3)
    {M : Finset (Fin (n * 8) × Fin (n * 8))} (hm : IsMatching (marriage n es) M)
    (hf : ∀ m, (m, partner c m) ∈ M) (u v : Fin n) (a b : Fin 8) :
    Blocks (marriage n es) M (person u a) (person v b) ↔
      u < v ∧ Edge es u v ∧ a = b ∧ a.val = (c u).val ∧ b.val = (c v).val := by
  rw [blocks_perfect hm (partner c) (partner_involutive c) hf,
    marriage_man, marriage_woman, partner_person, partner_person,
    person_val, person_val, person_val, person_val,
    preference_strict_state _ _ _ _ (neighbors_outside es true u a),
    preference_strict_state _ _ _ _ (neighbors_outside es false v b)]
  constructor
  · rintro ⟨⟨ha, hp⟩, ⟨hb, hq⟩⟩
    have hca := (c u).isLt
    have hcb := (c v).isLt
    rcases hp with hp | hp
    · omega
    obtain ⟨huv, he, hab⟩ := neighbors_mem.mp (by simpa only [person_val] using hp)
    exact ⟨huv, he, hab, ha, hb⟩
  · rintro ⟨huv, he, rfl, ha, hb⟩
    refine ⟨⟨ha, .inr ?_⟩, ⟨hb, .inr ?_⟩⟩
    · simpa only [person_val] using (neighbors_mem.mpr ⟨huv, he, rfl⟩ :
        (person v a).val ∈ neighbors n es true u a)
    · simpa only [person_val] using (neighbors_mem.mpr ⟨huv, he.elim Or.inr Or.inl, rfl⟩ :
        (person u a).val ∈ neighbors n es false v a)

private def stateMatching {n : ℕ} (c : Fin n → Fin 3) : Finset (Fin (n * 8) × Fin (n * 8)) :=
  Finset.univ.image fun m => (m, partner c m)

private theorem stateMatching_mem {n : ℕ} (c : Fin n → Fin 3) (m : Fin (n * 8)) :
    (m, partner c m) ∈ stateMatching c := Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩

private theorem stateMatching_card {n : ℕ} (c : Fin n → Fin 3) :
    (stateMatching c).card = n * 8 := by
  rw [stateMatching, Finset.card_image_of_injOn (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  simp

private theorem stateMatching_matching {n : ℕ} (es : List (ℕ × ℕ)) (c : Fin n → Fin 3) :
    IsMatching (marriage n es) (stateMatching c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨u, a⟩, rfl⟩ := finProdFinEquiv.surjective m
    rw [partner_person, marriage_man, marriage_woman, person_val, person_val]
    constructor
    · exact (preference_local _ _ _ _ (neighbors_outside es true u a)).mpr (state_allowed _ _)
    · apply (preference_local _ _ _ _ (neighbors_outside es false u (state (c u) a))).mpr
      simpa only [state_involutive (c u) a] using state_allowed (c u) (state (c u) a)
  · intro p hp q hq h
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨m', -, rfl⟩ := Finset.mem_image.mp hq
    dsimp only at h
    subst m'
    rfl
  · intro p hp q hq h
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨m', -, rfl⟩ := Finset.mem_image.mp hq
    have h' := (partner_involutive c).injective h
    subst m'
    rfl

private theorem feasible_iff_coloring {n : ℕ} (es : List (ℕ × ℕ)) :
    MaxCardinalitySMTIFeasible (marriage n es) ↔
      ∃ c : Fin n → Fin 3, ∀ u v : Fin n, u < v → Edge es u v → c u ≠ c v := by
  constructor
  · rintro ⟨M, hm, hs, hsize⟩
    obtain ⟨c, hc⟩ := marriage_partner es hm hsize
    have hf (m : Fin (n * 8)) : (m, partner c m) ∈ M := by
      obtain ⟨⟨u, a⟩, rfl⟩ := finProdFinEquiv.surjective m
      rw [partner_person]
      exact hc u a
    refine ⟨c, fun u v huv he h => ?_⟩
    let a : Fin 8 := ⟨(c u).val, by have h := (c u).isLt; omega⟩
    exact hs _ _ ((blocks_states es c hm hf u v a a).mpr
      ⟨huv, he, rfl, rfl, congrArg Fin.val h⟩)
  · rintro ⟨c, hc⟩
    refine ⟨stateMatching c, stateMatching_matching es c, ?_, ?_⟩
    · intro m w hb
      obtain ⟨⟨u, a⟩, rfl⟩ := finProdFinEquiv.surjective m
      obtain ⟨⟨v, b⟩, rfl⟩ := finProdFinEquiv.surjective w
      obtain ⟨huv, he, rfl, ha, hb⟩ :=
        (blocks_states es c (stateMatching_matching es c) (stateMatching_mem c) u v a b).mp hb
      exact hc u v huv he (Fin.ext (ha.symm.trans hb))
    · exact le_of_eq (stateMatching_card c).symm

private theorem neighbors_nodup (n : ℕ) (es : List (ℕ × ℕ)) (male : Bool) (u a : ℕ) :
    (neighbors n es male u a).Nodup := by
  have hn : (List.range n).Nodup := List.nodup_range
  apply (hn.filter _).map
  intro v w h
  dsimp only at h
  omega

private theorem preference_nodup (o : ℕ) (a : Fin 8) (xs : List ℕ) (hn : xs.Nodup)
    (hx : ∀ k : Fin 8, o + k.val ∉ xs) : (preference o a xs).flatten.Nodup := by
  have h0 : o ∉ xs := by simpa using hx 0
  have h1 : o + 1 ∉ xs := hx 1
  have h2 : o + 2 ∉ xs := hx 2
  have h3 : o + 3 ∉ xs := hx 3
  have h4 : o + 4 ∉ xs := hx 4
  have h5 : o + 5 ∉ xs := hx 5
  fin_cases a <;> simp_all [preference, List.nodup_append] <;> grind

private theorem preference_valid {n : ℕ} (es : List (ℕ × ℕ)) (male : Bool)
    (u : Fin n) (a : Fin 8) :
    (preference (8 * u.val) a (neighbors n es male u a)).flatten.Nodup ∧
      ∀ p ∈ (preference (8 * u.val) a (neighbors n es male u a)).flatten, p < n * 8 := by
  refine ⟨preference_nodup _ _ _ (neighbors_nodup _ _ _ _ _) (neighbors_outside es male u a), ?_⟩
  intro p hp
  have hacc : Acceptable (preference (8 * u.val) a (neighbors n es male u a)) p :=
    List.mem_flatten.mp hp
  rcases preference_range _ _ _ _ hacc with h | ⟨-, h⟩
  · have hu := u.isLt
    omega
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    have hv' := List.mem_range.mp (List.mem_filter.mp hv).1
    have ha := a.isLt
    omega

private theorem marriage_wellFormed {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) :
    WellFormed (marriage n es) := by
  refine ⟨by simp, by simp, ?_, by change 0 < n * 8; omega⟩
  intro L hL
  simp only [List.mem_append, List.mem_ofFn] at hL
  rcases hL with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact preference_valid es true (row m) (port m)
  · exact preference_valid es false (row m) (port m)

open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Word := List Bool

private noncomputable def rangeTape (q : Polynomial ℕ) (arg out : Word) : Word :=
  delimit out ++ (delimit arg ++
    List.replicate ((Polynomial.C 2 * Polynomial.X * q).eval arg.length) false)

private theorem rangeTape_length (q : Polynomial ℕ) (arg out : Word) :
    (rangeTape q arg out).length =
      2 * out.length + 2 * arg.length + 2 * arg.length * q.eval arg.length + 2 := by
  simp only [rangeTape, List.length_append, length_delimit, List.length_replicate,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private noncomputable def rangeNext (q : Polynomial ℕ) (f : Word → ℕ → Word) (s : Word) : Word :=
  let arg := firstFrame (afterFrame s)
  let smaller := delimit (firstFrame arg).tail ++ afterFrame arg
  rangeTape q smaller (f (afterFrame arg) (firstFrame arg).tail.length ++ firstFrame s)

private noncomputable def rangeStep (q : Polynomial ℕ) (f : Word → ℕ → Word) (s : Word) : Word :=
  if (firstFrame (firstFrame (afterFrame s))).isEmpty then s
  else if (rangeNext q f s).length ≤ s.length then rangeNext q f s else s

private theorem rangeStep_tape (q : Polynomial ℕ) (f : Word → ℕ → Word)
    (hq : ∀ arg : Word, (f (afterFrame arg) (firstFrame arg).length).length ≤ q.eval arg.length)
    (ctx r out : Word) (b : Bool) :
    rangeStep q f (rangeTape q (delimit (b :: r) ++ ctx) out) =
      rangeTape q (delimit r ++ ctx) (f ctx r.length ++ out) := by
  have hn : (delimit r ++ ctx).length + 1 ≤ (delimit (b :: r) ++ ctx).length := by
    simp only [List.length_append, length_delimit, List.length_cons]
    omega
  have hm := TM2Composition.eval_mono q (show (delimit r ++ ctx).length ≤
    (delimit (b :: r) ++ ctx).length by omega)
  have hf := hq (delimit r ++ ctx)
  simp only [firstFrame_delimit, afterFrame_delimit] at hf
  have hbudget := Nat.mul_le_mul hn hm
  rw [Nat.add_mul, Nat.one_mul] at hbudget
  have hpay : (delimit r ++ ctx).length * q.eval (delimit r ++ ctx).length +
      (f ctx r.length).length ≤
      (delimit (b :: r) ++ ctx).length * q.eval (delimit (b :: r) ++ ctx).length := by
    omega
  have hpay2 := Nat.mul_le_mul_left 2 hpay
  have he : rangeNext q f (rangeTape q (delimit (b :: r) ++ ctx) out) =
      rangeTape q (delimit r ++ ctx) (f ctx r.length ++ out) := by
    simp [rangeNext, rangeTape]
  have hle : (rangeTape q (delimit r ++ ctx) (f ctx r.length ++ out)).length ≤
      (rangeTape q (delimit (b :: r) ++ ctx) out).length := by
    rw [rangeTape_length, rangeTape_length]
    rw [List.length_append]
    simp only [Nat.mul_add]
    simp only [Nat.mul_add, ← Nat.mul_assoc] at hpay2
    omega
  have hc : (firstFrame (firstFrame (afterFrame
      (rangeTape q (delimit (b :: r) ++ ctx) out)))).isEmpty = false := by
    simp [rangeTape]
  simp only [rangeStep, hc, Bool.false_eq_true, ↓reduceIte, he, ite_eq_left hle]

private theorem rangeStep_run (q : Polynomial ℕ) (f : Word → ℕ → Word)
    (hq : ∀ arg : Word, (f (afterFrame arg) (firstFrame arg).length).length ≤ q.eval arg.length)
    (ctx r out : Word) (k : ℕ) (hk : r.length ≤ k) :
    firstFrame ((rangeStep q f)^[k] (rangeTape q (delimit r ++ ctx) out)) =
      (List.range r.length).flatMap (f ctx) ++ out := by
  induction r generalizing out k with
  | nil =>
      rw [Function.iterate_fixed (f := rangeStep q f) (by simp [rangeStep, rangeTape])]
      simp [rangeTape]
  | cons b r ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
          rw [Function.iterate_succ_apply, rangeStep_tape q f hq,
            ih _ k (by simpa using hk)]
          simp [List.range_succ, List.flatMap_append, List.append_assoc]

private theorem poly_enumerate {ctx count : Word → Word} (hc : IsPolyTime ctx)
    (hn : IsPolyTime count) (f : Word → ℕ → Word)
    (hf : IsPolyTime (fun arg : Word => f (afterFrame arg) (firstFrame arg).length)) :
    IsPolyTime (fun s => (List.range (count s).length).flatMap (f (ctx s))) := by
  have hid : IsPolyTime (id : Word → Word) :=
    isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  obtain ⟨q, hq⟩ := hf.length_bound
  have hy := polyAfterFrame.comp polyFirstFrame
  have hs := polyPack (hy.comp (polyFirstFrame.comp polyTail)) (hy.comp polyAfterFrame)
  have hval : IsPolyTime (fun s =>
      f (afterFrame (firstFrame (afterFrame s)))
        (firstFrame (firstFrame (afterFrame s))).tail.length) := by
    simpa [Function.comp_def] using hs.comp hf
  have hnext : IsPolyTime (rangeNext q f) := by
    exact polyPack (polyAppend hval polyFirstFrame)
      (polyPack hs (hs.comp (polySize (Polynomial.C 2 * Polynomial.X * q))))
  have hp : IsPolyTime (rangeStep q f) := by
    change IsPolyTime (fun s => if (firstFrame (firstFrame (afterFrame s))).isEmpty then s
      else if (rangeNext q f s).length ≤ s.length then rangeNext q f s else s)
    simpa only [Function.comp_def, id_eq, decide_eq_true_eq] using
      polyIte ((hy.comp polyFirstFrame).comp polyIsEmpty) hid
        (polyIte ((polyPair hid hnext).comp polyLengthLe) hnext hid)
  have hi := hp.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [rangeStep]
    split_ifs <;> omega)
  let arg (s : Word) := delimit (count s) ++ ctx s
  have ha : IsPolyTime arg := polyPack hn hc
  let init (s : Word) := rangeTape q (arg s) []
  have hinit : IsPolyTime init := polyPack (polyConst [])
    (polyPack ha (ha.comp (polySize (Polynomial.C 2 * Polynomial.X * q))))
  convert (hinit.comp hi).comp polyFirstFrame using 2 with s
  have hlen : (count s).length ≤ (bitEncode (init s)).length + 1 := by
    simp only [init, rangeTape, arg, length_bitEncode_bits, List.length_append, length_delimit]
    omega
  simpa only [init, arg, List.append_nil, Function.comp_def] using
    (rangeStep_run q f hq (ctx s) (count s) [] _ hlen).symm

open Computability
open MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Transducer

private theorem polyCount {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime (fun s => encodeNat (f s).length) := by
  have hbin : IsPolyTime (fun s : Word => encodeNat s.length) := by
    apply Cslib.Complexity.Host.isPolyTime_reduction
      (c := UnaryNat.component false) (cX := EmitSS.K.A)
      (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
      (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
    intro s
    let S : ∀ k, List (EmitSS.Γ k) := Function.update (fun _ => []) EmitSS.K.A
      (s.map fun _ => EmitSS.U)
    obtain ⟨v, T, hr, ho, _⟩ := UnaryNat.run_raw s.length [] false S
      (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
    exact ⟨v, T, by simpa [UnaryNat.component, S] using hr, by simpa using ho⟩
  exact hf.comp hbin

private theorem polyAnd {p q : Word → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => p s && q s) := by
  convert polyIteB hp hq (polyHead (polyConst [false])) using 2 with s
  cases p s <;> rfl

private theorem polyOr {p q : Word → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => p s || q s) := by
  convert polyIteB hp (polyHead (polyConst [true])) hq using 2 with s
  cases p s <;> rfl

private def edgeTest (c e : Word) : Bool :=
  (decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame e))) ||
  (decide (decodeNat (firstFrame c) = decodeNat (afterFrame e)) &&
    decide (decodeNat (afterFrame c) = decodeNat (firstFrame e)))

private theorem polyEdgeTest :
    IsPolyTime (fun s => edgeTest (firstFrame s) (afterFrame s)) :=
  polyOr
    (polyAnd (polyNatEq (polyFirstFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    (polyAnd (polyNatEq (polyFirstFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)))

private def edgeRaw (es : Word) (u v : ℕ) : Bool :=
  anyF edgeTest (delimit (encodeNat u) ++ encodeNat v) es

private theorem edgeRaw_encode (es : List (ℕ × ℕ)) (u v : ℕ) :
    edgeRaw (bitEncode es) u v = decide (Edge es u v) := by
  unfold edgeRaw anyF
  change (match undelimitBlocks ((es.map bitEncode).map delimit).flatten with
    | some bs => bs.any (edgeTest (delimit (encodeNat u) ++ encodeNat v))
    | none => false) = _
  rw [undelimitBlocks_flatten_delimit]
  simp only [List.any_map, Function.comp_def]
  have heq : (fun e : ℕ × ℕ => edgeTest (delimit (encodeNat u) ++ encodeNat v)
      (bitEncode e)) = (fun e => decide ((u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1))) := by
    funext e
    change edgeTest _ (delimit (encodeNat e.1) ++ encodeNat e.2) = _
    apply Bool.eq_iff_iff.mpr
    simp [edgeTest]
  rw [heq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, h | h⟩
    · have hp : e = (u, v) := Prod.ext h.1.symm h.2.symm
      exact .inl (hp ▸ he)
    · have hp : e = (v, u) := Prod.ext h.2.symm h.1.symm
      exact .inr (hp ▸ he)
  · rintro (h | h)
    · exact ⟨(u, v), h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, .inr ⟨rfl, rfl⟩⟩

private def neighborChunk (male : Bool) (a : Fin 8) (c : Word) (v : ℕ) : Word :=
  let u := decodeNat (afterFrame c)
  if (if male then decide (u < v) else decide (v < u)) && edgeRaw (firstFrame c) u v
  then delimit (encodeNat (8 * v + a.val)) else []

private theorem polyNeighborChunk (male : Bool) (a : Fin 8) :
    IsPolyTime (fun s => neighborChunk male a (afterFrame s) (firstFrame s).length) := by
  have hv := polyCount polyFirstFrame
  have hu := polyAfterFrame.comp polyAfterFrame
  have hun := hu.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have he := polyAnyF polyEdgeTest (polyPack hun hv)
    (polyAfterFrame.comp polyFirstFrame)
  have hlt : IsPolyTime (fun s => if male then
      decide (decodeNat (afterFrame (afterFrame s)) < (firstFrame s).length)
      else decide ((firstFrame s).length < decodeNat (afterFrame (afterFrame s)))) := by
    cases male with
    | false => simpa using polyNatLt hv hu
    | true => simpa using polyNatLt hu hv
  have hout := (polyEncodeAdd (polyEncodeMul (polyConst (encodeNat 8)) hv)
    (polyConst (encodeNat a.val))).comp polyDelimit
  simpa [neighborChunk, edgeRaw, Function.comp_def,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] using
    polyIte (polyAnd hlt he) hout (polyConst [])

private def neighborsRaw (male : Bool) (a : Fin 8) (c : Word) (u : ℕ) : Word :=
  (List.range (firstFrame c).length).flatMap
    (neighborChunk male a (delimit (afterFrame c) ++ encodeNat u))

private theorem polyNeighborsRaw (male : Bool) (a : Fin 8) :
    IsPolyTime (fun s => neighborsRaw male a (afterFrame s) (firstFrame s).length) := by
  apply poly_enumerate (polyPack (polyAfterFrame.comp polyAfterFrame)
    (polyCount polyFirstFrame)) (polyAfterFrame.comp polyFirstFrame)
    (neighborChunk male a) (polyNeighborChunk male a)

private theorem neighborsRaw_encode (n u : ℕ) (es : List (ℕ × ℕ)) (male : Bool)
    (a : Fin 8) :
    neighborsRaw male a (delimit (List.replicate n false) ++ bitEncode es) u =
      bitEncode (neighbors n es male u a) := by
  simp only [neighborsRaw, firstFrame_delimit, afterFrame_delimit, List.length_replicate]
  conv_rhs => rw [bitEncode_eq_flatMap]
  simp only [neighbors, List.flatMap_map, BinaryNatEncoding.bitEncode_nat]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    cases male with
    | false =>
      by_cases h : v < u ∧ Edge es u v <;>
        simp [neighborChunk, edgeRaw_encode, ih, h]
    | true =>
      by_cases h : u < v ∧ Edge es u v <;>
        simp [neighborChunk, edgeRaw_encode, ih, h]

private def prefRaw (o : ℕ) (a : Fin 8) (xs : Word) : Word :=
  if a.val < 3 then
    delimit (delimit (encodeNat (o + a.val + 3))) ++
      (delimit xs ++ delimit (delimit (encodeNat (o + a.val))))
  else if a.val < 6 then
    delimit (delimit (encodeNat (o + (a.val - 3))) ++ delimit (encodeNat (o + 6)))
  else if a = 6 then
    delimit (delimit (encodeNat (o + 3)) ++
      (delimit (encodeNat (o + 4)) ++ delimit (encodeNat (o + 5))))
  else delimit (delimit (encodeNat (o + 7)))

private theorem prefRaw_encode (o : ℕ) (a : Fin 8) (xs : List ℕ) :
    prefRaw o a (bitEncode xs) = bitEncode (preference o a xs) := by
  fin_cases a <;> simp [prefRaw, preference, bitEncode_cons,
    show bitEncode ([] : List ℕ) = [] from rfl,
    show bitEncode ([] : List (List ℕ)) = [] from rfl]

private theorem polyPrefRaw {o xs : Word → Word} (ho : IsPolyTime o)
    (hxs : IsPolyTime xs) (a : Fin 8) :
    IsPolyTime (fun s => prefRaw (decodeNat (o s)) a (xs s)) := by
  have hn (k : ℕ) : IsPolyTime (fun s => delimit (encodeNat (decodeNat (o s) + k))) := by
    simpa [Function.comp_def] using
      (polyEncodeAdd ho (polyConst (encodeNat k))).comp polyDelimit
  by_cases h3 : a.val < 3
  · simp only [prefRaw, h3, ↓reduceIte]
    simpa [Nat.add_assoc, Function.comp_def] using polyAppend ((hn (a.val + 3)).comp polyDelimit)
      (polyPack hxs ((hn a.val).comp polyDelimit))
  · by_cases h6 : a.val < 6
    · simpa only [prefRaw, h3, h6, ↓reduceIte, Function.comp_def] using
        (polyAppend (hn (a.val - 3)) (hn 6)).comp polyDelimit
    · by_cases h7 : a = 6
      · simpa [prefRaw, h7, Function.comp_def] using
          (polyAppend (hn 3) (polyAppend (hn 4) (hn 5))).comp polyDelimit
      · simpa only [prefRaw, h3, h6, h7, ↓reduceIte, Function.comp_def] using
          (hn 7).comp polyDelimit

private def rowChunk (male : Bool) (a : Fin 8) (c : Word) (u : ℕ) : Word :=
  delimit (prefRaw (8 * u) a (neighborsRaw male a c u))

private theorem polyRowChunk (male : Bool) (a : Fin 8) :
    IsPolyTime (fun s => rowChunk male a (afterFrame s) (firstFrame s).length) := by
  simpa [rowChunk, Function.comp_def] using
    (polyPrefRaw (polyEncodeMul (polyConst (encodeNat 8)) (polyCount polyFirstFrame))
      (polyNeighborsRaw male a) a).comp polyDelimit

private theorem polyFiniteChunks {α : Type} (l : List α) (f : α → Word → Word)
    (hf : ∀ a ∈ l, IsPolyTime (f a)) : IsPolyTime (fun s => l.flatMap (fun a => f a s)) := by
  induction l with
  | nil => exact polyConst []
  | cons a l ih =>
    exact polyAppend (hf a (by simp)) (ih (fun b hb => hf b (by simp [hb])))

private def allRows (male : Bool) (c : Word) : Word :=
  (List.range (firstFrame c).length).flatMap fun u =>
    (List.finRange 8).flatMap fun a => rowChunk male a c u

private theorem polyAllRows (male : Bool) : IsPolyTime (allRows male) := by
  have hid : IsPolyTime (id : Word → Word) :=
    isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  apply poly_enumerate hid polyFirstFrame
    (fun c u => (List.finRange 8).flatMap fun a => rowChunk male a c u)
  exact polyFiniteChunks _ _ (fun a _ => polyRowChunk male a)

private theorem allRows_encode (n : ℕ) (es : List (ℕ × ℕ)) (male : Bool) :
    allRows male (delimit (List.replicate n false) ++ bitEncode es) =
      bitEncode (List.ofFn fun m : Fin (n * 8) =>
        preference (8 * (row m).val) (port m) (neighbors n es male (row m) (port m))) := by
  simp only [allRows, firstFrame_delimit, List.length_replicate, rowChunk,
    neighborsRaw_encode, prefRaw_encode]
  rw [bitEncode_eq_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  simp only [List.flatMap_def, List.map_ofFn, ← List.ofFn_eq_map]
  rw [List.ofFn_mul, List.flatten_flatten, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext u
  congr 1
  apply congrArg List.ofFn
  funext a
  simp only [Function.comp_apply]
  have hd : (a.val + u.val * 8) / 8 = u.val := by omega
  simp [row, port, finProdFinEquiv, Nat.mul_comm, Nat.add_comm,
    hd, Fin.modNat, Nat.mod_eq_of_lt a.isLt]

private def boundedCount (s : Word) : Word := List.replicate (4 * s.length + 1) false

private theorem polyBoundedCount : IsPolyTime boundedCount := by
  convert polySize (Polynomial.C 4 * Polynomial.X + 1) using 2 with s
  simp only [boundedCount, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]

private def reduction (s : Word) : Word :=
  let c := delimit (boundedCount s) ++ firstFrame (afterFrame (convF s))
  let n := encodeNat (8 * (boundedCount s).length)
  delimit n ++ (delimit (allRows true c) ++ (delimit (allRows false c) ++ n))

private theorem polyReduction : IsPolyTime reduction := by
  have hc := polyPack polyBoundedCount
    ((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame)
  have hn : IsPolyTime (fun s => encodeNat (8 * (boundedCount s).length)) := by
    simpa using polyEncodeMul (polyConst (encodeNat 8)) (polyCount polyBoundedCount)
  exact polyPack hn (polyPack (hc.comp (polyAllRows true))
    (polyPack (hc.comp (polyAllRows false)) hn))

private theorem feasible_iff_natColor {n : ℕ} (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    MaxCardinalitySMTIFeasible (marriage n es) ↔ ∃ c, ColProper c es := by
  rw [feasible_iff_coloring]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun k => if h : k < n then c ⟨k, h⟩ else 0, fun e he => ?_⟩
    obtain ⟨h1, h2, hne⟩ := hb e he
    simp only [h1, h2, dite_true]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hc ⟨e.1, h1⟩ ⟨e.2, h2⟩ hlt (.inl he)
    · exact (hc ⟨e.2, h2⟩ ⟨e.1, h1⟩ hlt (.inr he)).symm
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c u, fun u v _ he => ?_⟩
    rcases he with he | he
    · exact hc (u, v) he
    · exact (hc (v, u) he).symm

private theorem reduction_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reduction (encodeE n es) =
      bitEncode (marriage (4 * (encodeE n es).length + 1) (gad n es)) := by
  have hf : firstFrame (afterFrame (bitEncode (target n es))) = bitEncode (gad n es) := by
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    simp
  unfold reduction
  rw [convF_encodeE, hf]
  simp only [boundedCount, List.length_replicate, allRows_encode]
  change delimit (encodeNat (8 * (4 * (encodeE n es).length + 1))) ++ _ =
    delimit (encodeNat ((4 * (encodeE n es).length + 1) * 8)) ++ _
  simp only [Nat.mul_comm]
  rfl

private theorem encoding_bound (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 3 * es.length ≤ 4 * (encodeE n es).length + 1 := by
  have he : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp [edgeBits]
    | cons e es ih => simp [edgeBits] at ih ⊢; omega
  rw [encodeE_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem reduction_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = maxCardinalitySMTIDec (reduction (encodeE n es)) := by
  let N := 4 * (encodeE n es).length + 1
  have hN : n + 3 * es.length ≤ N := encoding_bound n es
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg := (gad_good n es n le_rfl hb').2
  have hgm : ∀ e ∈ gad n es,
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  have hgN : ∀ e ∈ gad n es, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 := by
    intro e he
    have h := hgm e he
    exact ⟨h.1.trans_le hN, h.2.1.trans_le hN, h.2.2⟩
  have hc : MaxCardinalitySMTIFeasible (marriage N (gad n es)) ↔
      (edgeGraph n es).Colorable 3 := by
    rw [feasible_iff_natColor _ hgN, ← colorable_iff_exists_colProper hgm]
    exact colorable_target_iff hb
  rw [reduction_encodeE]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [maxCardinalitySMTIDec, bitDecode_bitEncode, decide_eq_true_eq]
  change _ ↔ WellFormed (marriage N (gad n es)) ∧
    MaxCardinalitySMTIFeasible (marriage N (gad n es))
  rw [hc]
  exact ⟨fun h => ⟨marriage_wellFormed (by dsimp [N]; omega) _, h.2⟩,
    fun h => ⟨hb', h.2⟩⟩

/-- **SAT reduces to MAX CARDINALITY SMTI.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Manlove, Irving, Iwama, Miyazaki, and Morita (2002), Lemma
2.1; Iwama, Manlove, Miyazaki, and Morita (1999). -/
public theorem satDec_polyManyOneRed_maxCardinalitySMTI :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxCardinalitySMTIDec
    := by
  refine ⟨reduction ∘ reduceCol, isPolyTime_reduceCol.comp polyReduction, fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, h, hb⟩ := reduceCol_range x
  rw [h]
  exact reduction_correct hb

end MetaMathlibExt.Complexity.NPComplete.MaxCardinalitySMTI
