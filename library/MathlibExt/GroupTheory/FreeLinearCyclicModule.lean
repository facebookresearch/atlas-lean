/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeLinearAction
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# A cyclic additive module with bijective differences

Enumerate the signed domain and affine equation requests. The union of the finite stages gives
linear automorphisms. A closed path would occur at a finite stage, and surjectivity for powers
follows by factoring the difference polynomial over the coefficient field.
-/

@[expose] public section

noncomputable section

namespace FreeLinearAction

private theorem countable_field : Countable K := by
  let : Countable (Polynomial ℚ) := AddMonoidAlgebra.coeff_injective.countable
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun p : Polynomial ℚ => (p.aroots K).finite_toSet.countable)).mono
  intro x _
  exact Set.mem_iUnion.mpr ⟨minpoly ℚ x, Polynomial.mem_aroots.mpr
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), minpoly.aeval ℚ x⟩⟩

private abbrev Request := (Letter × V) ⊕ ((Σ n : ℕ, Cycle (n + 1)) × K × V)

private def Met : Request → Graph → Prop
  | .inl (a, x), E => Generated E x ∧ ∃ y, E a x y
  | .inr (⟨_, C⟩, z, v), E => z ≠ 0 → ∃ x, Path E C.word x (z • x + v)

variable {E D : Graph} {l : List Letter} {x y : V}

private theorem path_mono (le : E ≤ D) (h : Path E l x y) : Path D l x y := by
  induction l generalizing x with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨z, he, hp⟩ := h
    exact ⟨z, le a x z he, ih hp⟩

private theorem met_mono (r : Request) (le : E ≤ D) (h : Met r E) : Met r D := by
  rcases r with ⟨a, x⟩ | ⟨⟨n, C⟩, z, v⟩
  · obtain ⟨g, y, he⟩ := h
    exact ⟨g.mono le, y, le a x y he⟩
  · intro hz
    obtain ⟨u, hu⟩ := h hz
    exact ⟨u, path_mono le hu⟩

private abbrev Partial := {E : Graph // Stage E ∧ Reserve E}

private theorem extend (S : Partial) (r : Request) :
    ∃ T : Partial, S.val ≤ T.val ∧ Met r T.val := by
  rcases r with ⟨a, x⟩ | ⟨⟨n, C⟩, z, v⟩
  · obtain ⟨D, le, h, hr, hg⟩ := S.property.1.fill S.property.2 a x
    exact ⟨⟨D, h, hr⟩, le, hg⟩
  · by_cases hz : z = 0
    · exact ⟨S, le_rfl, fun hn => (hn hz).elim⟩
    obtain ⟨D, le, h, hr, hs⟩ := C.solve S.property.1 S.property.2 hz v
    exact ⟨⟨D, h, hr⟩, le, fun _ => hs⟩

private theorem chain : ∃ F : ℕ → Graph, Monotone F ∧ (∀ n, Stage (F n)) ∧
    ∀ r : Request, ∃ n, Met r (F n) := by
  let : Countable K := countable_field
  let (n : ℕ) : Finite (Cycle (n + 1)) := Finite.of_injective Cycle.w (by
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ (h : a = b)
    subst b
    rfl)
  obtain ⟨f, hf⟩ := exists_surjective_nat Request
  obtain ⟨E, he⟩ := initial
  let F : ℕ → Partial := Nat.rec ⟨E, he⟩ fun n S => (extend S (f n)).choose
  refine ⟨fun n => (F n).val, monotone_nat_of_le_succ fun n =>
    (extend (F n) (f n)).choose_spec.1, fun n => (F n).property.1, ?_⟩
  intro r
  obtain ⟨n, rfl⟩ := hf r
  exact ⟨n + 1, (extend (F n) (f n)).choose_spec.2⟩

private def union (F : ℕ → Graph) : Graph := fun a x y => ∃ n, F n a x y

private theorem union_linear {F : ℕ → Graph} (hm : Monotone F) (h : ∀ n, Stage (F n)) :
    Linear (union F) := by
  refine ⟨fun a => ⟨0, (h 0).zero a⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨n, e⟩
    exact ⟨n, (h n).flip e⟩
  · rintro a x y u v ⟨n, e⟩ ⟨m, g⟩
    exact ⟨max n m, (h _).add (hm (le_max_left ..) a x y e) (hm (le_max_right ..) a u v g)⟩
  · rintro _ _ _ c ⟨n, e⟩
    exact ⟨n, (h n).smul c e⟩
  · rintro _ _ ⟨n, e⟩
    exact (h n).ker e

private theorem finite_path {F : ℕ → Graph} (hm : Monotone F) (hp : Path (union F) l x y) :
    ∃ n, Path (F n) l x y := by
  induction l generalizing x with
  | nil => exact ⟨0, hp⟩
  | cons a l ih =>
    obtain ⟨z, ⟨n, e⟩, hs⟩ := hp
    obtain ⟨m, ht⟩ := ih hs
    exact ⟨max n m, z, hm (le_max_left ..) a x z e, path_mono (hm (le_max_right ..)) ht⟩

private structure Complete (E : Graph) : Prop extends Linear E where
  total (a : Letter) (x : V) : ∃ y, E a x y
  cyclic (x : V) : Generated E x
  localPath {l : List Letter} {x y : V} : Path E l x y → ∃ D, Stage D ∧ Path D l x y
  solve {d : ℕ} [NeZero d] (C : Cycle d) (z : K) (v : V) :
    z ≠ 0 → ∃ x, Path E C.word x (z • x + v)

private theorem complete : ∃ E, Complete E := by
  obtain ⟨F, hm, hs, hf⟩ := chain
  have hall (r : Request) : Met r (union F) := by
    obtain ⟨n, hn⟩ := hf r
    exact met_mono r (fun _ _ _ h => ⟨n, h⟩) hn
  refine ⟨_, union_linear hm hs, fun a x => (hall (.inl (a, x))).2,
    fun x => (hall (.inl ((0, true), x))).1, ?_, ?_⟩
  · intro l x y hp
    obtain ⟨n, hn⟩ := finite_path hm hp
    exact ⟨_, hs n, hn⟩
  · rintro (_ | d) hd C z v
    · exact (hd.out rfl).elim
    · exact hall (.inr (⟨d, C⟩, z, v))

section Words

open FreeGroup

-- Unroll a cyclically reduced word periodically. The test across the join is essential for
-- extending a closed path in both directions.
private theorem periodic_letters (hl : IsCyclicallyReduced l) (hne : l ≠ []) :
    ∃ a : ℕ → Letter, (∀ i, a (i + l.length) = a i) ∧ (∀ i, a (i + 1) ≠ rev (a i)) ∧
      l = List.ofFn fun i : Fin l.length => a i.val := by
  have hn := List.length_pos_iff.mpr hne
  let a (i : ℕ) := l[i % l.length]'(Nat.mod_lt _ hn)
  refine ⟨a, fun i => by simp [a], ?_, ?_⟩
  · intro i
    have hm := Nat.mod_lt i hn
    have adj : (a i).1 = (a (i + 1)).1 → (a i).2 = (a (i + 1)).2 := by
      have eq : (i + 1) % l.length = (i % l.length + 1) % l.length :=
        (Nat.mod_add_mod _ _ _).symm
      by_cases hs : i % l.length + 1 < l.length
      · rw [Nat.mod_eq_of_lt hs] at eq
        simpa only [a, eq] using (List.isChain_iff_getElem.mp hl.1) (i % l.length) hs
      · have he : i % l.length + 1 = l.length := by omega
        rw [he, Nat.mod_self] at eq
        apply hl.2
        · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          simp [a, show l.length - 1 = i % l.length by omega]
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn]
          simp [a, eq]
    intro he
    rw [he] at adj
    simp [rev] at adj
  · apply List.ext_getElem (by simp)
    intro i hi _
    simp [a, Nat.mod_eq_of_lt hi]

private theorem reverse_cyclic (hl : IsCyclicallyReduced l) : IsCyclicallyReduced l.reverse := by
  constructor
  · rw [FreeGroup.IsReduced, List.isChain_reverse]
    exact hl.1.imp fun _ _ h he => (h he.symm).symm
  · rw [List.getLast?_reverse, List.head?_reverse]
    exact fun a ha b hb he => (hl.2 b hb a ha he.symm).symm

private theorem steps_of_path (n : ℕ) (a : ℕ → Letter)
    (hp : Path E (List.ofFn fun i : Fin n => a i.val) x y) :
    ∃ u : ℕ → V, u 0 = x ∧ u n = y ∧ ∀ i < n, E (a i) (u i) (u (i + 1)) := by
  induction n generalizing a x with
  | zero => exact ⟨fun _ => x, rfl, by simpa [Path] using hp, by simp⟩
  | succ n ih =>
    rw [List.ofFn_succ, Path] at hp
    obtain ⟨z, hz, ht⟩ := hp
    obtain ⟨u, hu, hv, he⟩ := ih (x := z) (fun i => a (i + 1)) ht
    refine ⟨fun i => Nat.casesOn i x u, rfl, hv, ?_⟩
    rintro (_ | i) hi
    · exact (show E (a 0) x (u 0) by rw [hu]; exact hz)
    · exact he i (by omega)

private theorem no_closed (h : Stage E) (hl : IsCyclicallyReduced l) (hne : l ≠ [])
    (hp : Path E l x x) : x = 0 := by
  obtain ⟨a, per, ha, he⟩ := periodic_letters hl hne
  have hn := List.length_pos_iff.mpr hne
  let n := l.length
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u, h₀, h₁, hu⟩ := steps_of_path n a (x := x) (y := x) (by rw [← he]; exact hp)
  let i (t : ℤ) := (t : ZMod n).val
  have next (t : ℤ) : i (t + 1) = (i t + 1) % n := by
    rw [← ZMod.val_natCast]
    simp [i]
  have test (t : ℤ) : i t + 1 = n ∨ i t + 1 < n :=
    (Nat.succ_le_of_lt (ZMod.val_lt (t : ZMod n))).eq_or_lt
  have hr : Reduced (fun t => a (i t)) := by
    intro t
    dsimp only
    rw [next]
    rcases test t with ht | ht
    · have hh := ha (i t)
      rw [ht] at hh ⊢
      rw [Nat.mod_self]
      have heq : a n = a 0 := by simpa [n] using per 0
      rwa [heq] at hh
    · rw [Nat.mod_eq_of_lt ht]
      exact ha _
  have steps (t : ℤ) : E (a (i t)) (u (i t)) (u (i (t + 1))) := by
    have ht := hu (i t) (ZMod.val_lt _)
    rw [next]
    rcases test t with heq | heq
    · rw [heq] at ht ⊢
      rwa [Nat.mod_self, h₀, ← h₁]
    · rwa [Nat.mod_eq_of_lt heq]
  simpa [i, h₀] using h.free _ (fun t => u (i t)) hr steps 0

private theorem mod_period {a : ℕ → Letter} {d : ℕ} (h : ∀ i, a (i + d) = a i)
    (n : ℕ) : a (n % d) = a n := by
  have step (i k : ℕ) : a (i + d * k) = a i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, h, ih]
  exact (step (n % d) (n / d)).symm.trans (congrArg a (Nat.mod_add_div n d))

private theorem primitive_period (a : ℕ → Letter) {n : ℕ} (hn : 0 < n)
    (h : ∀ i, a (i + n) = a i) (ha : ∀ i, a (i + 1) ≠ rev (a i)) :
    ∃ d : ℕ, d ≠ 0 ∧ d ∣ n ∧ ∃ C : Cycle d, ∀ i : ℕ, C.w i = a i := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ ∀ i, a (i + m) = a i := ⟨n, hn, h⟩
  let d := Nat.find hex
  obtain ⟨hd, per⟩ := Nat.find_spec hex
  let : NeZero d := ⟨hd.ne'⟩
  have least (m : ℕ) (hm : m < d) (hp : ∀ i, a (i + m) = a i) : m = 0 := by
    by_contra hn'
    exact Nat.find_min hex hm ⟨Nat.pos_of_ne_zero hn', hp⟩
  have dvd : d ∣ n := by
    apply Nat.dvd_of_mod_eq_zero
    apply least _ (Nat.mod_lt _ hd)
    intro i
    rw [← mod_period per (i + n % d), Nat.add_mod_mod, mod_period per, h]
  let w := fun j : ZMod d => a j.val
  have hw (i : ℕ) : w i = a i := by rw [show w i = a ((i : ZMod d).val) from rfl,
    ZMod.val_natCast, mod_period per]
  have red (j : ZMod d) : w (j + 1) ≠ rev (w j) := by
    conv => lhs; arg 1; lhs; rw [← ZMod.natCast_zmod_val j]
    rw [← Nat.cast_add_one, hw]
    exact ha j.val
  have prim (j : ZMod d) (hj : ∀ i, w (j + i) = w i) : j = 0 := by
    have hh := least j.val j.val_lt (fun i => by
      rw [← hw, ← hw i, Nat.cast_add, ZMod.natCast_zmod_val, add_comm, hj])
    exact (ZMod.natCast_zmod_val j).symm.trans (by rw [hh, Nat.cast_zero])
  exact ⟨d, hd.ne', dvd, ⟨w, red, prim⟩, hw⟩

private theorem blocks {d : ℕ} (C : Cycle d) (k : ℕ) :
    List.ofFn (fun i : Fin (d * k) => C.w i.val) = (List.replicate k C.word).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, List.ofFn_add, List.replicate_succ', List.flatten_concat, ← ih]
    simp [Cycle.word, Fin.natAdd]

private theorem power_word (hl : IsCyclicallyReduced l) (hne : l ≠ []) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ (C : Cycle d) (k : ℕ), k ≠ 0 ∧ l = (List.replicate k C.word).flatten := by
  obtain ⟨a, per, ha, he⟩ := periodic_letters hl hne
  have hn := List.length_pos_iff.mpr hne
  obtain ⟨d, hd, ⟨k, hk⟩, C, hw⟩ := primitive_period a hn per ha
  refine ⟨d, hd, C, k, fun h => hn.ne' (by rw [hk, h, mul_zero]), ?_⟩
  rw [← blocks]
  exact he.trans (by rw [List.ofFn_congr hk]; simp [hw])

end Words

section Operators

open Polynomial

-- Evaluate the factorization one factor at a time: the target endomorphism ring need not
-- be commutative, but the image of the polynomial algebra is commutative.
private theorem onto_power (T : V ≃ₗ[K] V) (h : ∀ c : K, c ≠ 0 →
    Function.Surjective fun x => T x - c • x) {k : ℕ} (hk : k ≠ 0) :
    Function.Surjective fun x => (T ^ k) x - x := by
  let A := T.toLinearMap
  have onto (s : Multiset K) : Function.Surjective
      (aeval A ((s.map fun c => X - C c).prod)) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, map_one]
      exact Function.surjective_id
    | cons c s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
      have hc : Function.Surjective (fun x => T x - c • x) := by
        by_cases he : c = 0
        · simpa [he] using T.surjective
        · exact h c he
      exact hc.comp ih
  have hp := onto ((X ^ k - C 1 : Polynomial K).roots)
  rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_X_pow_sub_C 1 hk), map_sub,
    map_pow, aeval_X, aeval_C, map_one] at hp
  intro y
  obtain ⟨x, hx⟩ := hp y
  exact ⟨x, by simpa only [LinearMap.sub_apply, pow_apply_eq_iterate, one_apply_eq_self,
    show ⇑A = ⇑T from rfl] using hx⟩

end Operators

private abbrev H := FreeGroup (Fin 4)

namespace Complete

private def gen (h : Complete E) (i : Fin 4) : V ≃ₗ[K] V where
  toFun x := (h.total (i, true) x).choose
  invFun y := (h.total (i, false) y).choose
  left_inv x := h.unique (h.total _ _).choose_spec (h.flip (h.total (i, true) x).choose_spec)
  right_inv y := h.unique (h.total _ _).choose_spec (h.flip (h.total (i, false) y).choose_spec)
  map_add' x y := h.unique (h.total _ _).choose_spec
    (h.add (h.total _ x).choose_spec (h.total _ y).choose_spec)
  map_smul' c x := h.unique (h.total _ _).choose_spec (h.smul c (h.total _ x).choose_spec)

private def act (h : Complete E) : H →* (V ≃ₗ[K] V) := FreeGroup.lift h.gen

private theorem letter (h : Complete E) (a : Letter) (x : V) :
    E a x (h.act (FreeGroup.mk [a]) x) := by
  rcases a with ⟨i, _ | _⟩
  · rw [FreeGroup.mk_eq_inv_of, map_inv, act, FreeGroup.lift_apply_of]
    exact (h.total (i, false) x).choose_spec
  · rw [FreeGroup.mk_eq_of, act, FreeGroup.lift_apply_of]
    exact (h.total (i, true) x).choose_spec

private theorem path (h : Complete E) (l : List Letter) (x y : V) :
    Path E l x y ↔ h.act (FreeGroup.mk l.reverse) x = y := by
  induction l generalizing x with
  | nil =>
    change x = y ↔ h.act 1 x = y
    rw [map_one]
    rfl
  | cons a l ih =>
    rw [Path, List.reverse_cons, ← FreeGroup.mul_mk, map_mul, mul_apply_eq_comp]
    constructor
    · rintro ⟨z, hz, hp⟩
      rw [h.unique (h.letter a x) hz]
      exact (ih z).mp hp
    · exact fun he => ⟨_, h.letter a x, (ih _).mpr he⟩

private theorem power (h : Complete E) (l : List Letter) (k : ℕ) :
    h.act (FreeGroup.mk (List.replicate k l).flatten.reverse) =
      h.act (FreeGroup.mk l.reverse) ^ k := by
  induction k with
  | zero =>
    change h.act 1 = _
    rw [map_one, pow_zero]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ← FreeGroup.mul_mk,
      map_mul, ih, pow_succ]

private theorem cyclic_bijective (h : Complete E) (hl : FreeGroup.IsCyclicallyReduced l)
    (hne : l ≠ []) : Function.Bijective fun x => h.act (FreeGroup.mk l.reverse) x - x := by
  constructor
  · intro x y he
    apply sub_eq_zero.mp
    have hp : Path E l (x - y) (x - y) := by
      rw [h.path, map_sub]
      rw [sub_eq_sub_iff_add_eq_add] at he ⊢
      exact he.trans (add_comm ..)
    obtain ⟨D, hd, hp'⟩ := h.localPath hp
    exact no_closed hd hl hne hp'
  · obtain ⟨d, hd, C, k, hk, rfl⟩ := power_word hl hne
    let : NeZero d := ⟨hd⟩
    rw [h.power]
    apply onto_power _ _ hk
    intro c hc v
    obtain ⟨x, hx⟩ := h.solve C c v hc
    exact ⟨x, sub_eq_iff_eq_add'.mpr ((h.path _ _ _).mp hx)⟩

private theorem bijective (h : Complete E) (g : H) (hg : g ≠ 1) :
    Function.Bijective fun x => h.act g x - x := by
  let l := FreeGroup.reduceCyclically g.toWord
  let c := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord)
  have eq : g = c * FreeGroup.mk l * c⁻¹ := by
    dsimp [c, l]
    rw [FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]
  have hne : l ≠ [] := by
    intro he
    rw [he, show FreeGroup.mk ([] : List Letter) = 1 from rfl, mul_one, mul_inv_cancel] at eq
    exact hg eq
  have hl : FreeGroup.IsCyclicallyReduced l :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hbij := h.cyclic_bijective (reverse_cyclic hl) (by simpa using hne)
  rw [List.reverse_reverse] at hbij
  convert (h.act c).bijective.comp (hbij.comp ((h.act c)⁻¹).bijective) using 1
  funext x
  rw [eq, map_mul, map_mul, map_inv, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [Function.comp_apply, map_sub]
  rw [show h.act c ((h.act c)⁻¹ x) = x from (h.act c).apply_symm_apply x]

end Complete

/-- The free group on four generators acts linearly with bijective differences from the identity
for every nonidentity element. The orbit of `seed` generates the entire *additive group*: every
invariant additive subgroup containing `seed` contains every vector. -/
theorem exists_action : ∃ A : FreeGroup (Fin 4) →* (V ≃ₗ[K] V),
    (∀ g, g ≠ 1 → Function.Bijective fun x => A g x - x) ∧
    ∀ U : AddSubgroup V, seed ∈ U → (∀ g x, x ∈ U → A g x ∈ U) → ∀ x, x ∈ U := by
  obtain ⟨E, h⟩ := complete
  refine ⟨h.act, h.bijective, fun U hs hu x => h.cyclic x U hs ?_⟩
  intro a y z he hy
  rw [h.unique he (h.letter a y)]
  exact hu _ _ hy

end FreeLinearAction
