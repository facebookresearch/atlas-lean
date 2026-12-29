/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Words in the elements of odd order

Let `H` be a finite group. We count, modulo powers of `2`, the words of length `2 ^ m` in the
elements of odd order of `H` whose product lies in a given union of conjugacy classes
(see the private lemma `card_words_modEq`).

The main result is `exists_oddClassFunction`: a `2`-adic cluster point `e` of the counts is a class
function with values in `ℤ_[2]` whose sum is a unit, which vanishes on the elements of even order,
and which pairs with the translate `F (u * n * ·)` of a class function `F` as with `F (u * ·)`,
whenever `n` lies in a normal subgroup of odd order of the centralizer of the `2`-element `u`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TwoAutomorphismSquare

open Function Filter Topology

/-! ### Self-maps of `2`-power order -/

-- The number of points of minimal period `n` is divisible by `n`: the cyclic group of order `n`
-- acts freely on them.
private theorem dvd_card_minimalPeriod {X : Type*} [Finite X] (ρ : X → X) {n : ℕ} (hn : 0 < n) :
    n ∣ Nat.card {x : X // minimalPeriod ρ x = n} := by
  classical
  have := Fintype.ofFinite X
  have : NeZero n := ⟨hn.ne'⟩
  let Y := {x : X // minimalPeriod ρ x = n}
  let σ : Y → Y := fun y => ⟨ρ y.1, by
    rw [minimalPeriod_apply (minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [y.2]; exact hn)),
      y.2]⟩
  have hσval : ∀ (k : ℕ) (y : Y), ((σ^[k] y : Y) : X) = ρ^[k] y.1 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [iterate_succ_apply, iterate_succ_apply, ih]
  have hσn : ∀ y : Y, σ^[n] y = y := fun y => Subtype.ext <| by
    rw [hσval]
    simpa [IsPeriodicPt, IsFixedPt, y.2] using isPeriodicPt_minimalPeriod ρ y.1
  let act : MulAction (Multiplicative (ZMod n)) Y :=
    { smul := fun a y => σ^[(Multiplicative.toAdd a).val] y
      one_smul := fun y => by
        change σ^[(0 : ZMod n).val] y = y
        simp
      mul_smul := fun a b y => by
        change σ^[(Multiplicative.toAdd a + Multiplicative.toAdd b).val] y =
          σ^[(Multiplicative.toAdd a).val] (σ^[(Multiplicative.toAdd b).val] y)
        rw [← iterate_add_apply, ZMod.val_add]
        exact IsPeriodicPt.iterate_mod_apply (hσn y) _ }
  have hfree : ∀ y : Y, MulAction.stabilizer (Multiplicative (ZMod n)) y = ⊥ := by
    refine fun y => eq_bot_iff.mpr fun a ha => ?_
    have h1 : IsPeriodicPt ρ (Multiplicative.toAdd a).val y.1 :=
      (hσval _ y).symm.trans (congrArg Subtype.val ha)
    have h2 := h1.minimalPeriod_dvd
    rw [y.2] at h2
    exact Multiplicative.toAdd.injective
      ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _)))
  rw [Nat.card_eq_fintype_card,
    MulAction.card_eq_sum_card_group_div_card_stabilizer (Multiplicative (ZMod n)) Y]
  refine Finset.dvd_sum fun q _ => ?_
  rw [Fintype.card_eq_nat_card (α := MulAction.stabilizer _ _), hfree]
  simp

-- Counting points of a self-map `ρ` with `ρ ^ 2 ^ r = id` modulo powers of `2`.
private theorem card_modEq_card_fix {X : Type*} [Finite X] (ρ : X → X) {r : ℕ}
    (hρ : ∀ x, ρ^[2 ^ r] x = x) (k : ℕ) :
    Nat.card X ≡ Nat.card {x : X // ρ^[2 ^ k] x = x} [MOD 2 ^ (k + 1)] := by
  classical
  have hper : ∀ i x, ρ^[2 ^ i] x = x ↔ minimalPeriod ρ x ∣ 2 ^ i := fun i x =>
    isPeriodicPt_iff_minimalPeriod_dvd
  -- the points fixed by `ρ ^ 2 ^ (j + 1)` but not by `ρ ^ 2 ^ j` have period `2 ^ (j + 1)`
  have step : ∀ j : ℕ, Nat.card {x : X // ρ^[2 ^ (j + 1)] x = x} ≡
      Nat.card {x : X // ρ^[2 ^ j] x = x} [MOD 2 ^ (j + 1)] := by
    intro j
    have hsplit : Nat.card {x : X // ρ^[2 ^ (j + 1)] x = x} =
        Nat.card {x : X // ρ^[2 ^ j] x = x} +
          Nat.card {x : X // minimalPeriod ρ x = 2 ^ (j + 1)} := by
      rw [← Nat.card_sum]
      refine Nat.card_congr ((Equiv.subtypeEquivRight fun x => ?_).trans
        (subtypeOrEquiv _ _ (Pi.disjoint_iff.mpr fun x => Prop.disjoint_iff.mpr ?_)))
      · rw [hper, hper, Nat.dvd_prime_pow Nat.prime_two, Nat.dvd_prime_pow Nat.prime_two]
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases hi.lt_or_eq with h | rfl
          · exact Or.inl ⟨i, by omega, hx⟩
          · exact Or.inr hx
        · rintro (⟨i, hi, hx⟩ | hx)
          · exact ⟨i, by omega, hx⟩
          · exact ⟨j + 1, le_rfl, hx⟩
      · rintro ⟨h1, h2⟩
        rw [hper, h2, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h1
        omega
    rw [hsplit]
    simpa using Nat.ModEq.add_left (Nat.card {x : X // ρ^[2 ^ j] x = x})
      (Nat.modEq_zero_iff_dvd.mpr (dvd_card_minimalPeriod ρ (n := 2 ^ (j + 1)) (by positivity)))
  have hdesc : ∀ d : ℕ, Nat.card {x : X // ρ^[2 ^ (k + d)] x = x} ≡
      Nat.card {x : X // ρ^[2 ^ k] x = x} [MOD 2 ^ (k + 1)] := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => exact ((step (k + d)).of_dvd (pow_dvd_pow 2 (by omega))).trans ih
  have hall : Nat.card {x : X // ρ^[2 ^ (k + r)] x = x} = Nat.card X := by
    refine Nat.card_congr (Equiv.subtypeUnivEquiv fun x => ?_)
    rw [add_comm, pow_add, iterate_mul]
    exact iterate_fixed (hρ x) _
  rw [← hall]
  exact hdesc r

/-! ### Words and the twisted cyclic shift -/

section Words
variable {H : Type*} [Group H] {u : H} {E : Set H} {N : ℕ} {P : Set H}

-- Words `f 0, …, f (N - 1)` in `E` with `u * f 0 * ⋯ * f (N - 1) ∈ P`.
private def words (u : H) (E : Set H) (N : ℕ) (P : Set H) : Set (Fin N → H) :=
  {f | (∀ i, f i ∈ E) ∧ u * (List.ofFn f).prod ∈ P}

-- The same words, continued to sequences by `f (i + N) = u * f i * u⁻¹`.
private def twistedWords (u : H) (E : Set H) (N : ℕ) (P : Set H) : Set (ℕ → H) :=
  {f | (∀ i, f i ∈ E) ∧ (∀ i, f (i + N) = u * f i * u⁻¹) ∧ u * ((List.range N).map f).prod ∈ P}

private theorem twistedWords_add_mul {f : ℕ → H} (hf : f ∈ twistedWords u E N P) (k j : ℕ) :
    f (j + k * N) = u ^ k * f j * (u ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show j + (k + 1) * N = (j + k * N) + N by ring, hf.2.1, ih, pow_succ']
    group

private theorem card_twistedWords (hN : 0 < N) (hE : ∀ h ∈ E, u * h * u⁻¹ ∈ E) :
    Nat.card (twistedWords u E N P) = Nat.card (words u E N P) := by
  have hEk : ∀ (k : ℕ), ∀ h ∈ E, u ^ k * h * (u ^ k)⁻¹ ∈ E := by
    intro k
    induction k with
    | zero => intro h hh; simpa using hh
    | succ k ih =>
      intro h hh
      have e : u ^ (k + 1) * h * (u ^ (k + 1))⁻¹ = u * (u ^ k * h * (u ^ k)⁻¹) * u⁻¹ := by
        rw [pow_succ']; group
      rw [e]; exact hE _ (ih h hh)
  have hprod : ∀ f : ℕ → H,
      ((List.range N).map f).prod = (List.ofFn fun i : Fin N => f i).prod := by
    intro f
    congr 1
    apply List.ext_getElem <;> simp
  -- the continuation of a finite word, and its restriction to the first `N` letters
  let c : (Fin N → H) → ℕ → H := fun g i =>
    u ^ (i / N) * g ⟨i % N, Nat.mod_lt _ hN⟩ * (u ^ (i / N))⁻¹
  have hc : ∀ g : Fin N → H, (fun i : Fin N => c g i) = g := by
    intro g
    funext i
    simp only [c, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2, pow_zero, one_mul, inv_one, mul_one]
  refine Nat.card_congr
    { toFun := fun f => ⟨fun i => f.1 i, fun i => f.2.1 i, by rw [← hprod]; exact f.2.2.2⟩
      invFun := fun g => ⟨c g.1, fun i => hEk _ _ (g.2.1 _), fun i => by
          simp only [c, Nat.add_div_right i hN, Nat.add_mod_right]
          rw [pow_succ']; group, by rw [hprod, hc]; exact g.2.2⟩
      left_inv := fun f => Subtype.ext <| funext fun i => by
        change u ^ (i / N) * f.1 (i % N) * (u ^ (i / N))⁻¹ = f.1 i
        rw [← twistedWords_add_mul f.2, Nat.mod_add_div']
      right_inv := fun g => Subtype.ext (hc g.1) }

private theorem finite_twistedWords [Finite H] (hN : 0 < N) : Finite (twistedWords u E N P) := by
  refine Finite.of_injective (fun f : twistedWords u E N P => fun i : Fin N => f.1 i) ?_
  refine fun f g hfg => Subtype.ext (funext fun i => ?_)
  rw [← Nat.mod_add_div' i N, twistedWords_add_mul f.2, twistedWords_add_mul g.2]
  have := congrFun hfg ⟨i % N, Nat.mod_lt _ hN⟩
  simp only at this
  rw [this]

-- The shift preserves twisted words, since it conjugates their value by `f N`.
private theorem shift_mem_twistedWords (hP : ∀ g ∈ P, ∀ h : H, h * g * h⁻¹ ∈ P) {f : ℕ → H}
    (hf : f ∈ twistedWords u E N P) : (fun i => f (i + 1)) ∈ twistedWords u E N P := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun i => h1 _, fun i => ?_, ?_⟩
  · change f (i + N + 1) = u * f (i + 1) * u⁻¹
    rw [← h2 (i + 1), add_right_comm]
  · have e1 : ((List.range N).map f).prod * f N =
        f 0 * ((List.range N).map fun i => f (i + 1)).prod := by
      have : ((List.range (N + 1)).map f).prod = ((List.range N).map f).prod * f N := by
        rw [List.range_succ]; simp
      rw [← this, List.range_succ_eq_map]
      simp [Function.comp_def]
    have e2 : f N = u * f 0 * u⁻¹ := by simpa using h2 0
    have e3 : u * ((List.range N).map fun i => f (i + 1)).prod =
        (f N)⁻¹ * (u * ((List.range N).map f).prod) * ((f N)⁻¹)⁻¹ := by
      rw [inv_inv, mul_assoc, mul_assoc, e1, e2]; group
    rw [e3]
    exact hP _ h3 _

-- Modulo `2 ^ (k + 1)`, only the twisted words of period `2 ^ k` count.
private theorem card_words_modEq [Finite H] {a : ℕ} (hu : u ^ 2 ^ a = 1) (m : ℕ)
    (hE : ∀ h ∈ E, u * h * u⁻¹ ∈ E) (hP : ∀ g ∈ P, ∀ h : H, h * g * h⁻¹ ∈ P) (k : ℕ) :
    Nat.card (words u E (2 ^ m) P) ≡ Nat.card {f : ℕ → H //
      f ∈ twistedWords u E (2 ^ m) P ∧ ∀ i, f (i + 2 ^ k) = f i} [MOD 2 ^ (k + 1)] := by
  have hN : 0 < 2 ^ m := by positivity
  have := finite_twistedWords (u := u) (E := E) (P := P) hN
  rw [← card_twistedWords hN hE]
  let ρ : twistedWords u E (2 ^ m) P → twistedWords u E (2 ^ m) P := fun f =>
    ⟨_, shift_mem_twistedWords hP f.2⟩
  have hρ : ∀ (j : ℕ) (f : twistedWords u E (2 ^ m) P) (i : ℕ), (ρ^[j] f).1 i = f.1 (i + j) := by
    intro j
    induction j with
    | zero => intro f i; rfl
    | succ j ih =>
      intro f i
      rw [iterate_succ_apply, ih]
      exact congrArg f.1 (add_assoc i j 1)
  refine (card_modEq_card_fix ρ (r := a + m)
    (fun f => Subtype.ext <| funext fun i => ?_) k).trans ?_
  · rw [hρ, pow_add, twistedWords_add_mul f.2, hu]
    simp
  · rw [Nat.card_congr ((Equiv.subtypeEquivRight fun f => ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun f => f ∈ twistedWords u E (2 ^ m) P)
        (fun f => ∀ i, f (i + 2 ^ k) = f i)))]
    exact ⟨fun hf i => by rw [← hρ, hf], fun hf => Subtype.ext <| funext fun i => by
      rw [hρ]; exact hf i⟩

-- Two alphabets with the same letters commuting with `u` give the same counts.
private theorem card_words_congr [Finite H] {a : ℕ} (hu : u ^ 2 ^ a = 1) {E' : Set H} (m : ℕ)
    (hE : ∀ h ∈ E, u * h * u⁻¹ ∈ E) (hE' : ∀ h ∈ E', u * h * u⁻¹ ∈ E')
    (hEE' : ∀ h, Commute u h → (h ∈ E ↔ h ∈ E')) (hP : ∀ g ∈ P, ∀ h : H, h * g * h⁻¹ ∈ P) :
    Nat.card (words u E (2 ^ m) P) ≡ Nat.card (words u E' (2 ^ m) P) [MOD 2 ^ (m + 1)] := by
  refine (card_words_modEq hu m hE hP m).trans
    (Nat.ModEq.trans ?_ (card_words_modEq hu m hE' hP m).symm)
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun f => and_congr_left fun h => ?_)]
  refine and_congr_left fun h' => forall_congr' fun i => hEE' _ ?_
  have h1 := h'.1 i
  rw [h i] at h1
  exact (mul_inv_eq_iff_eq_mul.mp h1.symm)

private theorem prod_range_of_periodic {f : ℕ → H} {d : ℕ} (hf : ∀ i, f (i + d) = f i) (c : ℕ) :
    ((List.range (d * c)).map f).prod = ((List.range d).map f).prod ^ c := by
  have hf' : ∀ c i, f (d * c + i) = f i := by
    intro c
    induction c with
    | zero => intro i; simp
    | succ c ih => intro i; rw [show d * (c + 1) + i = (d * c + i) + d by ring, hf, ih]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [mul_add, mul_one, List.range_add, List.map_append, List.prod_append, ih, pow_succ,
      List.map_map]
    exact congrArg (_ * List.prod ·) (List.map_congr_left fun i _ => hf' c i)

-- Counts of words with values of even order are divisible by large powers of `2`.
private theorem two_pow_dvd_card_words [Finite H] (E : Set H) (k a : ℕ)
    (hP : ∀ g ∈ P, ∀ h : H, h * g * h⁻¹ ∈ P) (ha : ∀ g : H, g ^ 2 ^ a ∉ P) :
    2 ^ (k + 1) ∣ Nat.card (words 1 E (2 ^ (k + a)) P) := by
  rw [← Nat.modEq_zero_iff_dvd]
  refine (card_words_modEq (a := 0) (by simp) (k + a) (by simp) hP k).trans ?_
  have : IsEmpty {f : ℕ → H //
      f ∈ twistedWords 1 E (2 ^ (k + a)) P ∧ ∀ i, f (i + 2 ^ k) = f i} := by
    refine ⟨fun ⟨f, ⟨_, _, h3⟩, h4⟩ => ?_⟩
    rw [pow_add, prod_range_of_periodic h4, one_mul] at h3
    exact ha _ h3
  rw [Nat.card_of_isEmpty]

end Words

/-! ### Words in the group ring -/

section GroupRing
variable {R : Type*} [CommRing R] {H : Type*} [Group H] [Fintype H]

-- The linear extension of a function on `H` to the group ring.
private def pairing (F : H → R) : MonoidAlgebra R H →ₗ[R] R where
  toFun a := ∑ g, a.coeff g * F g
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.mul_sum, mul_assoc]

omit [Group H] in
private theorem pairing_single (F : H → R) (g : H) (r : R) :
    pairing F (MonoidAlgebra.single g r) = r * F g := by
  classical
  change ∑ h, (MonoidAlgebra.single g r).coeff h * F h = _
  simp [Finsupp.single_apply]

private theorem pairing_of_mul (F : H → R) (u : H) (a : MonoidAlgebra R H) :
    pairing F (MonoidAlgebra.of R H u * a) = pairing (fun g => F (u * g)) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
  | single g r =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, pairing_single, pairing_single,
      one_mul]

variable (R) in
-- The sum of the elements of `E` in the group ring.
private noncomputable def letterSum (E : Finset H) : MonoidAlgebra R H :=
  ∑ h ∈ E, MonoidAlgebra.of R H h

-- The powers of `letterSum R E` count words in `E`.
private theorem pairing_letterSum_pow (E : Finset H) (P : Set H) (N : ℕ) : ∀ u : H,
    pairing (P.indicator 1) (MonoidAlgebra.of R H u * letterSum R E ^ N) =
      (Nat.card (words u (E : Set H) N P) : R) := by
  classical
  induction N with
  | zero =>
    intro u
    rw [pow_zero, mul_one, MonoidAlgebra.of_apply, pairing_single, one_mul]
    by_cases hu : u ∈ P
    · have : Unique (words u (E : Set H) 0 P) :=
        { default := ⟨fun i => i.elim0, fun i => i.elim0, by simpa using hu⟩
          uniq := fun f => Subtype.ext (Subsingleton.elim _ _) }
      simp [hu]
    · have : IsEmpty (words u (E : Set H) 0 P) := ⟨fun f => hu (by simpa using f.2.2)⟩
      simp [hu]
  | succ N ih =>
    intro u
    have h1 : MonoidAlgebra.of R H u * letterSum R E ^ (N + 1) =
        ∑ h ∈ E, MonoidAlgebra.of R H (u * h) * letterSum R E ^ N := by
      rw [pow_succ', ← mul_assoc, ← Finset.sum_mul]
      simp only [letterSum, Finset.mul_sum, map_mul]
    -- split off the first letter
    have e : words u (E : Set H) (N + 1) P ≃ Σ h : E, words (u * h) (E : Set H) N P :=
      { toFun := fun f => ⟨⟨f.1 0, f.2.1 0⟩, ⟨fun i => f.1 i.succ, fun i => f.2.1 _, by
          have := f.2.2
          rwa [List.ofFn_succ, List.prod_cons, ← mul_assoc] at this⟩⟩
        invFun := fun p => ⟨Fin.cons p.1.1 p.2.1, Fin.cases p.1.2 p.2.2.1, by
          rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
          exact p.2.2.2⟩
        left_inv := fun f => Subtype.ext (funext (Fin.cases rfl fun _ => rfl))
        right_inv := fun p => rfl }
    rw [h1, map_sum, Nat.card_congr e, Nat.card_sigma, Nat.cast_sum,
      Finset.sum_coe_sort E fun h => ((Nat.card (words (u * h) (E : Set H) N P) : ℕ) : R)]
    exact Finset.sum_congr rfl fun h _ => ih (u * h)

end GroupRing

/-! ### Elements of odd order -/

section Odd
variable {H : Type*} [Group H]

private theorem odd_orderOf_mul {M : Subgroup H} (hM : Odd (Nat.card M)) {w h : H} (hw : w ∈ M)
    (hh : ∀ m ∈ M, h * m * h⁻¹ ∈ M) (ho : Odd (orderOf h)) : Odd (orderOf (w * h)) := by
  have key : ∀ k : ℕ, (w * h) ^ k * (h ^ k)⁻¹ ∈ M := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : (w * h) ^ (k + 1) * (h ^ (k + 1))⁻¹ =
          w * (h * ((w * h) ^ k * (h ^ k)⁻¹) * h⁻¹) := by
        rw [pow_succ', pow_succ']; group
      rw [this]
      exact M.mul_mem hw (hh _ ih)
  have h1 := key (orderOf h)
  rw [pow_orderOf_eq_one, inv_one, mul_one] at h1
  have h2 := congrArg M.subtype (pow_card_eq_one' (x := (⟨_, h1⟩ : M)))
  rw [map_pow, map_one, Subgroup.subtype_apply, ← pow_mul] at h2
  exact (ho.mul hM).of_dvd_nat (orderOf_dvd_of_pow_eq_one h2)

/-- **Conjugate elements have the same order.** For all elements $g$ and $h$ of a group,
$g h g^{-1}$ has the same order as $h$. This is a corollary of Mathlib's `MulEquiv.orderOf_eq`,
applied to the automorphism `MulAut.conj g`. -/
theorem orderOf_conj (g h : H) : orderOf (g * h * g⁻¹) = orderOf h :=
  (MulAut.conj g).orderOf_eq h

variable [Finite H]

variable (H) in
-- The elements of odd order.
private noncomputable def oddElements : Finset H :=
  (Set.toFinite {h : H | Odd (orderOf h)}).toFinset

private theorem mem_oddElements {h : H} : h ∈ oddElements H ↔ Odd (orderOf h) := by
  simp [oddElements]

-- Inversion fixes only the identity among the elements of odd order.
private theorem odd_card_oddElements : Odd (oddElements H).card := by
  have hinv : ∀ x : oddElements H, x.1⁻¹ ∈ oddElements H := fun x => by
    rw [mem_oddElements, orderOf_inv]; exact mem_oddElements.mp x.2
  have h := card_modEq_card_fix (X := oddElements H) (fun x => ⟨x.1⁻¹, hinv x⟩) (r := 1)
    (fun x => Subtype.ext (by simp)) 0
  have hone : (1 : H) ∈ oddElements H := by simp [mem_oddElements]
  have huniq : ∀ x : oddElements H, x.1⁻¹ = x.1 → x.1 = 1 := by
    intro x hx
    have h2 : x.1 ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← hx]; simp
    have h4 := mem_oddElements.mp x.2
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2) with h5 | h5
    · exact orderOf_eq_one_iff.mp h5
    · rw [h5] at h4; exact absurd h4 (by decide)
  have h1 : Nat.card {x : oddElements H //
      (fun x : oddElements H => (⟨x.1⁻¹, hinv x⟩ : oddElements H))^[2 ^ 0] x = x} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩, ⟨⟨⟨1, hone⟩, Subtype.ext (by simp)⟩⟩⟩
    rw [huniq a.1 (by simpa using congrArg Subtype.val a.2),
      huniq b.1 (by simpa using congrArg Subtype.val b.2)]
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact Nat.odd_iff.mpr (by simpa [Nat.ModEq] using h)

end Odd

/-! ### The cluster point -/

section Limit
variable {H : Type*} [Group H] [Fintype H]

omit [Fintype H] in
private theorem commute_letterSum_oddElements [Finite H] {R : Type*} [CommRing R] (g : H) :
    Commute (MonoidAlgebra.of R H g) (letterSum R (oddElements H)) := by
  have := Fintype.ofFinite H
  unfold Commute SemiconjBy letterSum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_bij (fun h _ => g * h * g⁻¹) ?_ ?_ ?_ ?_
  · intro h hh
    rwa [mem_oddElements, orderOf_conj, ← mem_oddElements]
  · intro a _ b _ hab
    simpa using hab
  · intro b hb
    refine ⟨g⁻¹ * b * g, ?_, by group⟩
    have := orderOf_conj g⁻¹ b
    rw [inv_inv] at this
    rwa [mem_oddElements, this, ← mem_oddElements]
  · intro h _
    rw [← map_mul, ← map_mul]
    congr 1
    group

-- Translating by an element `n` of a normal subgroup of odd order of the centralizer of the
-- `2`-element `u` changes the counts by multiples of `2 ^ (m + 1)`.
private theorem pairing_congr {u : H} {a : ℕ} (hu : u ^ 2 ^ a = 1) {M : Subgroup H}
    (hM : Odd (Nat.card M)) (hMn : ∀ c, Commute u c → ∀ m ∈ M, c * m * c⁻¹ ∈ M)
    (hMu : ∀ m ∈ M, Commute u m) {n : H} (hn : n ∈ M) {P : Set H}
    (hP : ∀ g ∈ P, ∀ h : H, h * g * h⁻¹ ∈ P) (m : ℕ) :
    ∃ z : ℤ, pairing (P.indicator 1)
        (MonoidAlgebra.of ℤ_[2] H (u * n) * letterSum ℤ_[2] (oddElements H) ^ 2 ^ m) -
      pairing (P.indicator 1)
        (MonoidAlgebra.of ℤ_[2] H u * letterSum ℤ_[2] (oddElements H) ^ 2 ^ m) =
          ((2 ^ (m + 1) * z : ℤ) : ℤ_[2]) := by
  classical
  -- `n` has a `2 ^ m`-th root `w ∈ M`, which has odd order
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime (x := n) (n := 2 ^ m)
    ((Nat.coprime_two_left.mpr (hM.of_dvd_nat (M.orderOf_dvd_natCard hn))).pow_left m)
  rw [← pow_mul, mul_comm, pow_mul] at hj
  obtain ⟨w, hw⟩ : ∃ w, w = n ^ j := ⟨_, rfl⟩
  rw [← hw] at hj
  have hwM : w ∈ M := hw ▸ M.pow_mem hn j
  -- absorb `n = w ^ 2 ^ m` into the letters
  have h1 : MonoidAlgebra.of ℤ_[2] H (u * n) * letterSum ℤ_[2] (oddElements H) ^ 2 ^ m =
      MonoidAlgebra.of ℤ_[2] H u *
        letterSum ℤ_[2] ((oddElements H).image fun h => w * h) ^ 2 ^ m := by
    have h2 : letterSum ℤ_[2] ((oddElements H).image fun h => w * h) =
        MonoidAlgebra.of ℤ_[2] H w * letterSum ℤ_[2] (oddElements H) := by
      unfold letterSum
      rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel hab), Finset.mul_sum]
      simp_rw [map_mul]
    rw [h2, (commute_letterSum_oddElements w).mul_pow, ← map_pow, hj, map_mul, mul_assoc]
  rw [h1, pairing_letterSum_pow, pairing_letterSum_pow]
  have h3 := card_words_congr (P := P) hu (E := ((oddElements H).image fun h => w * h : Finset H))
    (E' := (oddElements H : Finset H)) m ?_ ?_ ?_ hP
  · obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp h3
    refine ⟨-z, ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat] at hz
    have := congrArg (Int.cast : ℤ → ℤ_[2]) hz
    push_cast at this ⊢
    linear_combination -this
  · intro h hh
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hh ⊢
    obtain ⟨b, hb, rfl⟩ := hh
    refine ⟨u * b * u⁻¹, by rwa [mem_oddElements, orderOf_conj, ← mem_oddElements], ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← (hMu w hwM).eq, mul_assoc u w b]
  · intro h hh
    rw [Finset.mem_coe] at hh ⊢
    rwa [mem_oddElements, orderOf_conj, ← mem_oddElements]
  · intro h hh
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [mem_oddElements] at hb ⊢
      refine odd_orderOf_mul hM hwM (hMn b ?_) hb
      simpa using (hMu w hwM).inv_right.mul_right hh
    · intro hb
      refine ⟨w⁻¹ * h, ?_, by group⟩
      rw [mem_oddElements] at hb ⊢
      exact odd_orderOf_mul hM (M.inv_mem hwM) (hMn h hh) hb

private theorem tendsto_zero_of_dvd (d : ℕ → ℤ_[2]) (b : ℕ)
    (hd : ∀ m, ∃ z : ℤ, d (m + b) = ((2 ^ (m + 1) * z : ℤ) : ℤ_[2])) :
    Tendsto d atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat b, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun m : ℕ => ((1 : ℝ) / 2) ^ m) (fun m => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨z, hz⟩ := hd m
  have h : ‖((2 ^ (m + 1) * z : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(m : ℤ)) :=
    PadicInt.norm_int_le_pow_iff_dvd.mpr ⟨2 * z, by push_cast; ring⟩
  rw [hz]
  refine h.trans (le_of_eq ?_)
  rw [zpow_neg, zpow_natCast, one_div, inv_pow, Nat.cast_ofNat]

/-- **A $2$-adic class function supported on elements of odd order.** For every finite group $H$
there is a function $e : H \to \mathbb{Z}_2$ with the following properties:

* $e$ is constant on conjugacy classes;
* $\sum_{g \in H} e(g)$ is a unit of $\mathbb{Z}_2$;
* $e(g) = 0$ if $g$ has even order;
* if the order of $u \in H$ is a power of $2$ and $n$ lies in a normal subgroup of odd order of the
  centralizer $C_H(u)$, then $\sum_{g \in H} e(g) F(u n g) = \sum_{g \in H} e(g) F(u g)$ for every
  function $F : H \to \mathbb{Z}_2$ that is constant on conjugacy classes. -/
theorem exists_oddClassFunction (H : Type*) [Group H] [Fintype H] : ∃ e : H → ℤ_[2],
    (∀ g h, e (h * g * h⁻¹) = e g) ∧ ‖∑ g, e g‖ = 1 ∧ (∀ g, Even (orderOf g) → e g = 0) ∧
    ∀ (u : H) (a : ℕ), u ^ 2 ^ a = 1 → ∀ M : Subgroup H, Odd (Nat.card M) →
      (∀ c, Commute u c → ∀ m ∈ M, c * m * c⁻¹ ∈ M) → (∀ m ∈ M, Commute u m) →
      ∀ n ∈ M, ∀ F : H → ℤ_[2], (∀ g h, F (h * g * h⁻¹) = F g) →
        ∑ g, e g * F (u * n * g) = ∑ g, e g * F (u * g) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, s = letterSum ℤ_[2] (oddElements H) := ⟨_, rfl⟩
  obtain ⟨e, φ, hφ, hlim⟩ :=
    CompactSpace.tendsto_subseq fun (m : ℕ) (g : H) => (s ^ 2 ^ m).coeff g
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hpt : ∀ g, Tendsto (fun k => (s ^ 2 ^ φ k).coeff g) atTop (𝓝 (e g)) :=
    tendsto_pi_nhds.mp hlim
  have hpair : ∀ F : H → ℤ_[2],
      Tendsto (fun k => pairing F (s ^ 2 ^ φ k)) atTop (𝓝 (∑ g, e g * F g)) := fun F =>
    tendsto_finsetSum _ fun g _ => (hpt g).mul_const _
  have hconj : ∀ g h, e (h * g * h⁻¹) = e g := by
    intro g h
    refine tendsto_nhds_unique (hpt (h * g * h⁻¹)) ((hpt g).congr fun k => ?_)
    have hc : Commute (MonoidAlgebra.of ℤ_[2] H h) (s ^ 2 ^ φ k) := by
      rw [hs]; exact (commute_letterSum_oddElements h).pow_right _
    have h1 := congrArg (fun a => MonoidAlgebra.coeff a (h * g)) hc.eq
    simp only [MonoidAlgebra.of_apply] at h1
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff g (by simp),
      MonoidAlgebra.coeff_mul_single_eq_coeff_mul (h * g * h⁻¹)
        (by intro a _; rw [eq_mul_inv_iff_mul_eq])] at h1
    simpa using h1
  refine ⟨e, hconj, ?_, ?_, ?_⟩
  · -- the sums are powers of the odd number of elements of odd order
    have h1 := (hpair (fun _ => 1)).norm
    simp only [mul_one] at h1
    refine tendsto_nhds_unique h1 ((tendsto_const_nhds (x := (1 : ℝ))).congr fun k => ?_)
    have h2 : ∀ a : MonoidAlgebra ℤ_[2] H,
        pairing (fun _ => (1 : ℤ_[2])) a = MonoidAlgebra.lift ℤ_[2] ℤ_[2] H 1 a := by
      intro a
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | single g r => rw [pairing_single, MonoidAlgebra.lift_single]; simp
    have h3 : MonoidAlgebra.lift ℤ_[2] ℤ_[2] H 1 s = ((oddElements H).card : ℤ) := by
      simp [hs, letterSum]
    have h4 : ‖(((oddElements H).card : ℤ) : ℤ_[2])‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => ?_)
      have h5 := (PadicInt.norm_int_lt_one_iff_dvd (p := 2) _).mp h
      exact (Nat.not_even_iff_odd.mpr odd_card_oddElements)
        (even_iff_two_dvd.mpr (by exact_mod_cast h5))
    rw [h2, map_pow, h3, norm_pow, h4, one_pow]
  · intro g hg
    -- the class of `g`
    let P : Set H := {x | ∃ h, h * g * h⁻¹ = x}
    have hP : ∀ x ∈ P, ∀ h : H, h * x * h⁻¹ ∈ P := by
      rintro x ⟨k, rfl⟩ h
      exact ⟨h * k, by group⟩
    have hno : ∀ x : H, x ^ 2 ^ Nat.card H ∉ P := by
      rintro x ⟨k, hk⟩
      obtain ⟨b, c, hc, hbc⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
      have h2 : b ≤ Nat.card H := (Nat.lt_two_pow_self).le.trans
        ((Nat.le_of_dvd (orderOf_pos x) ⟨c, hbc⟩).trans orderOf_le_card)
      have h3 : (x ^ 2 ^ Nat.card H) ^ c = 1 := by
        rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hbc]
        exact Nat.mul_dvd_mul (pow_dvd_pow 2 h2) dvd_rfl
      have h4 := hc.of_dvd_nat (orderOf_dvd_of_pow_eq_one h3)
      rw [← hk, orderOf_conj] at h4
      exact (Nat.not_even_iff_odd.mpr h4) hg
    have h0 : Tendsto (fun m => pairing (P.indicator 1) (s ^ 2 ^ m)) atTop (𝓝 0) := by
      refine tendsto_zero_of_dvd _ (Nat.card H) fun m => ?_
      have h1 := pairing_letterSum_pow (R := ℤ_[2]) (oddElements H) P (2 ^ (m + Nat.card H)) 1
      rw [map_one, one_mul, ← hs] at h1
      obtain ⟨z, hz⟩ := two_pow_dvd_card_words ((oddElements H : Finset H) : Set H) m _ hP hno
      refine ⟨z, ?_⟩
      rw [h1, hz]
      push_cast
      ring
    have h2 := tendsto_nhds_unique (hpair (P.indicator 1)) (h0.comp hφt)
    have h3 : ∑ x, e x * P.indicator 1 x = (Finset.univ.filter (· ∈ P)).card * e g := by
      simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Finset.sum_congr rfl (g := fun _ => e g), Finset.sum_const,
        nsmul_eq_mul]
      intro x hx
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hx).2
      exact hconj g k
    rw [h3] at h2
    refine (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr ?_)
    exact (Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by simp⟩⟩).ne'
  · intro u a hu M hM hMn hMu n hn F hF
    -- first for the indicator of a union of classes
    have key : ∀ P : Set H, (∀ g ∈ P, ∀ h : H, h * g * h⁻¹ ∈ P) →
        ∑ g, e g * P.indicator 1 (u * n * g) = ∑ g, e g * P.indicator 1 (u * g) := by
      intro P hP
      have h1 := (hpair fun g => P.indicator 1 (u * n * g)).sub
        (hpair fun g => P.indicator 1 (u * g))
      simp_rw [← pairing_of_mul (P.indicator (1 : H → ℤ_[2]))] at h1
      have h2 := tendsto_zero_of_dvd
        (fun m => pairing (P.indicator 1) (MonoidAlgebra.of _ H (u * n) * s ^ 2 ^ m) -
          pairing (P.indicator 1) (MonoidAlgebra.of _ H u * s ^ 2 ^ m)) 0
        fun m => by rw [hs]; exact pairing_congr hu hM hMn hMu hn hP m
      exact sub_eq_zero.mp (tendsto_nhds_unique h1 (h2.comp hφt))
    -- a class function is a combination of indicators of classes
    have h0 : ∀ x : H → H, ∑ g, e g * F (x g) = ∑ c : ConjClasses H,
        F c.out * ∑ g, e g * c.carrier.indicator 1 (x g) := by
      intro x
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single (ConjClasses.mk (x g))]
      · obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
          (Quotient.out_eq (ConjClasses.mk (x g))).symm)
        rw [Set.indicator_of_mem ConjClasses.mem_carrier_mk, ← hF (x g) c, hc]
        simp [mul_comm]
      · intro c _ hc
        rw [Set.indicator_of_notMem fun h => hc (ConjClasses.mem_carrier_iff_mk_eq.mp h).symm]
        simp
      · simp
    rw [h0, h0]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [key c.carrier]
    intro g hg h
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hg ⊢
    rw [← hg, ConjClasses.mk_eq_mk_iff_isConj]
    exact (isConj_iff.mpr ⟨h, rfl⟩).symm

end Limit

end MathlibExt.GroupTheory.TwoAutomorphismSquare
