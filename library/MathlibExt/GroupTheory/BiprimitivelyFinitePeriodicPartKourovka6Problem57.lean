/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Int.Interval

/-!
# Finite-order elements in biprimitively finite groups

`biprimitivelyFinitePeriodicPartSubgroup_refuted` answers Kourovka 6.57 negatively.
We lift reflections of the integer line to permutations of four-point fibers.
Their squares have finite, nonempty support, so a finite subgroup containing such
a square cannot be normalized by a lift of a nonzero translation.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BiprimitivelyFinitePeriodicPartKourovka6Problem57Wanted

/-- `G` is biprimitively finite (Kourovka 6.57; the definition of the OpenConjectures entry for
Kourovka 6.59): for every finite subgroup `H`, any two elements of prime order of `N_G(H) ⧸ H`
generate a finite subgroup. -/
def IsBiprimitivelyFinite (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, (H : Set G).Finite →
    ∀ a b : Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G)),
      (orderOf a).Prime → (orderOf b).Prime → Finite (Subgroup.closure {a, b})

/-- Kourovka 6.57 (V. P. Shunkov): in a biprimitively finite group the elements of finite order
form a subgroup, that is, a product of two elements of finite order has finite order. -/
def biprimitivelyFinitePeriodicPartSubgroup : Prop :=
  ∀ (G : Type) [Group G], IsBiprimitivelyFinite G →
    ∀ a b : G, IsOfFinOrder a → IsOfFinOrder b → IsOfFinOrder (a * b)

section Helpers

private abbrev X := ℤ × Fin 4

-- On opposite tails the fiber increments cancel. At the center they add to two.
private def step (c : ℤ) : Equiv.Perm X where
  toFun p := (2 * c - p.1, p.2 + if p.1 < 0 then 3 else 1)
  invFun p := (2 * c - p.1, p.2 - if 2 * c - p.1 < 0 then 3 else 1)
  left_inv := by
    rintro ⟨i, z⟩
    simp [show 2 * c - (2 * c - i) = i by omega]
  right_inv := by
    rintro ⟨i, z⟩
    simp [show 2 * c - (2 * c - i) = i by omega]

private def G := Subgroup.closure (Set.range step)

private def liftStep (c : ℤ) : G :=
  ⟨step c, Subgroup.subset_closure (Set.mem_range_self c)⟩

private def Acts (g : Equiv.Perm X) (u : ℤ → ℤ) (f : ℤ → Fin 4) : Prop :=
  ∀ i z, g (i, z) = (u i, z + f i)

private def Tails (f : ℤ → Fin 4) : Prop :=
  ∃ N : ℤ, ∀ i j, N < i → j < -N → f i + f j = 0

private def EvenShift (f : ℤ → Fin 4) : Prop := ∀ i, f i + f i = 0

private def OddShift (f : ℤ → Fin 4) : Prop := ∀ i, f i + f i = 2

private lemma fourth {g : Equiv.Perm X} {u : ℤ → ℤ} {f : ℤ → Fin 4}
    (h : Acts g u f) (hu : ∀ i, u (u i) = i)
    (hf : ∀ i, f i + f i = f (u i) + f (u i)) : g ^ 4 = 1 := by
  have aux : ∀ a b z : Fin 4, a + a = b + b → z + a + b + a + b = z := by decide
  unfold Acts at h
  rw [show g ^ 4 = g * (g * (g * g)) by simp [pow_succ']]
  ext ⟨i, z⟩ : 1
  simp only [Equiv.Perm.mul_apply, h, hu,
    aux _ _ _ (hf i), Equiv.Perm.one_apply]

private lemma step_fin (c : ℤ) : IsOfFinOrder (step c) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, ?_⟩
  apply fourth (u := fun i => 2 * c - i) (f := fun i => if i < 0 then 3 else 1)
    (fun _ _ => rfl) (by intro i; omega)
  intro i
  split_ifs <;> decide

-- The parity of every fiber increment records whether the base map reverses orientation.
private def Shape (g : Equiv.Perm X) : Prop :=
  ∃ (k : ℤ) (f : ℤ → Fin 4), Tails f ∧
    ((Acts g (fun i => i + 2 * k) f ∧ EvenShift f) ∨
     (Acts g (fun i => 2 * k - i) f ∧ OddShift f))

private lemma tails_step {f : ℤ → Fin 4} (hf : Tails f) (k : ℤ)
    (u : ℤ → ℤ) (hu : (∀ i, u i = i + k) ∨ (∀ i, u i = k - i)) :
    Tails (fun i => f i + if u i < 0 then 3 else 1) := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨max N (max k (-k)), ?_⟩
  intro i j hi hj
  have hij := hN i j (by omega) (by omega)
  have aux : ∀ a b : Fin 4, a + b = 0 →
      a + 1 + (b + 3) = 0 ∧ a + 3 + (b + 1) = 0 := by decide
  dsimp only
  rcases hu with h | h
  · rw [ite_eq_right (show ¬u i < 0 by rw [h]; omega), ite_eq_left (show u j < 0 by rw [h]; omega)]
    exact (aux _ _ hij).1
  · rw [ite_eq_left (show u i < 0 by rw [h]; omega), ite_eq_right (show ¬u j < 0 by rw [h]; omega)]
    exact (aux _ _ hij).2

private lemma shape (g : G) : Shape g.val := by
  have hg : g.val ∈ (Subgroup.closure (Set.range step)).toSubmonoid := g.property
  rw [Subgroup.closure_toSubmonoid_of_isOfFinOrder (by
    rintro _ ⟨c, rfl⟩
    exact step_fin c)] at hg
  generalize g.val = w at hg ⊢
  induction hg using Submonoid.closure_induction_left with
  | one =>
    exact ⟨0, fun _ => 0, ⟨0, by simp⟩, Or.inl ⟨by intro i z; simp, by intro; rfl⟩⟩
  | mul_left x hx y _ ih =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨k, f, ht, (⟨h, he⟩ | ⟨h, ho⟩)⟩ := ih
    · refine ⟨c - k, _, tails_step ht (2 * k) (fun i => i + 2 * k)
        (.inl fun _ => rfl), Or.inr ⟨?_, ?_⟩⟩
      · intro i z
        rw [Equiv.Perm.mul_apply, h, ← add_assoc]
        exact Prod.ext (by change 2 * c - (i + 2 * k) = 2 * (c - k) - i; omega) rfl
      · have aux : ∀ a : Fin 4, a + a = 0 →
            a + 3 + (a + 3) = 2 ∧ a + 1 + (a + 1) = 2 := by decide
        intro i
        dsimp only
        split
        · exact (aux _ (he i)).1
        · exact (aux _ (he i)).2
    · refine ⟨c - k, _, tails_step ht (2 * k) (fun i => 2 * k - i)
        (.inr fun _ => rfl), Or.inl ⟨?_, ?_⟩⟩
      · intro i z
        rw [Equiv.Perm.mul_apply, h, ← add_assoc]
        exact Prod.ext (by change 2 * c - (2 * k - i) = i + 2 * (c - k); omega) rfl
      · have aux : ∀ a : Fin 4, a + a = 2 →
            a + 3 + (a + 3) = 0 ∧ a + 1 + (a + 1) = 0 := by decide
        intro i
        dsimp only
        split
        · exact (aux _ (ho i)).1
        · exact (aux _ (ho i)).2

private def moved (g : G) : Set X := {p | g.val p ≠ p}

private lemma reflection_square {g : G} {k : ℤ} {f : ℤ → Fin 4}
    (h : Acts g.val (fun i => 2 * k - i) f) (ht : Tails f) (ho : OddShift f) :
    (moved (g ^ 2)).Finite ∧ (moved (g ^ 2)).Nonempty := by
  have act (i : ℤ) (z : Fin 4) :
      (g ^ 2 : G).val (i, z) = (i, z + (f i + f (2 * k - i))) := by
    rw [sq, Subgroup.coe_mul, Equiv.Perm.mul_apply, h, h, add_assoc]
    exact Prod.ext (show 2 * k - (2 * k - i) = i by omega) rfl
  constructor
  · obtain ⟨N, hN⟩ := ht
    refine ((Set.finite_Icc (min (-N) (2 * k - N)) (max N (2 * k + N))).prod
      (Set.finite_univ (α := Fin 4))).subset ?_
    rintro ⟨i, z⟩ hi
    refine ⟨?_, Set.mem_univ _⟩
    change i ∈ Set.Icc _ _
    rw [Set.mem_Icc]
    by_contra hn
    apply hi
    rw [act]
    have e : f i + f (2 * k - i) = 0 := by
      by_cases hi' : N < i ∧ 2 * k - i < -N
      · exact hN _ _ hi'.1 hi'.2
      · rw [add_comm]
        exact hN _ _ (by omega) (by omega)
    rw [e, add_zero]
  · refine ⟨(k, 0), ?_⟩
    change (g ^ 2 : G).val (k, 0) ≠ _
    rw [act, show 2 * k - k = k by omega, ho k, zero_add]
    simp

private def Translates (g : G) (d : ℤ) : Prop := ∀ p : X, (g.val p).1 = p.1 + d

private lemma orbit_injective {g : G} {d : ℤ} (ht : Translates g d) (hd : d ≠ 0)
    (p : X) : Function.Injective (fun n : ℕ => (g ^ n : G).val p) := by
  have aux (n : ℕ) : ((g ^ n : G).val p).1 = p.1 + n * d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Subgroup.coe_mul, Equiv.Perm.mul_apply, ht, ih, Nat.cast_succ,
        add_mul, one_mul, add_assoc]
  intro m n he
  have e := congrArg Prod.fst he
  rw [aux, aux] at e
  exact Int.ofNat_inj.mp (mul_right_cancel₀ hd (add_left_cancel e))

-- The orbit of a moved point lies in the union of the supports of the conjugates.
private lemma no_translation {H : Subgroup G} (hH : (H : Set G).Finite)
    {g h : G} (hg : g ∈ Subgroup.normalizer (H : Set G)) (hh : h ∈ H)
    (hf : (moved h).Finite) (hne : (moved h).Nonempty)
    {d : ℤ} (ht : Translates g d) : d = 0 := by
  by_contra hd
  obtain ⟨p, hp⟩ := hne
  let conj (x : G) := x * h * x⁻¹
  have eq (x : G) (q : X) : (conj x).val (x.val q) = x.val (h.val q) := by
    simp [conj]
  have mem (x : G) (q : X) : x.val q ∈ moved (conj x) ↔ q ∈ moved h := by
    change (conj x).val (x.val q) ≠ x.val q ↔ h.val q ≠ q
    rw [eq, Ne, Ne, x.val.injective.eq_iff]
  have fin : (Set.range (fun n : ℕ => conj (g ^ n))).Finite := by
    refine hH.subset ?_
    rintro _ ⟨n, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp (Subgroup.pow_mem _ hg n) h).mp hh
  have unionFin := fin.biUnion (t := moved) (by
    rintro _ ⟨n, rfl⟩
    refine (hf.image (g ^ n : G).val).subset ?_
    intro q
    obtain ⟨r, rfl⟩ := (g ^ n : G).val.surjective q
    exact fun hr => ⟨r, (mem _ _).mp hr, rfl⟩)
  apply Set.infinite_range_of_injective (orbit_injective ht hd p)
  refine unionFin.subset ?_
  rintro _ ⟨n, rfl⟩
  exact Set.mem_biUnion (Set.mem_range_self n) ((mem (g ^ n) p).mpr hp)

private lemma fourth_of_base {g : G} (hg : ∀ p : X, (g.val (g.val p)).1 = p.1) :
    g ^ 4 = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  obtain ⟨k, f, _, (⟨h, he⟩ | ⟨h, ho⟩)⟩ := shape g
  · apply fourth h _ (fun i => (he i).trans (he _).symm)
    intro i
    specialize hg (i, 0)
    rw [h, h] at hg
    exact hg
  · exact fourth h (by intro i; omega) (fun i => (ho i).trans (ho _).symm)

private def Base (g : G) : Prop :=
  (∀ p : X, (g.val p).1 = p.1) ∨
    (∃ k : ℤ, (∀ p : X, (g.val p).1 = 2 * k - p.1) ∧
      (moved (g ^ 2)).Finite ∧ (moved (g ^ 2)).Nonempty)

private lemma base_of_finite {g : G} (hg : IsOfFinOrder g) : Base g := by
  obtain ⟨k, f, ht, (⟨h, _⟩ | ⟨h, ho⟩)⟩ := shape g
  · have tr : Translates g (2 * k) := by
      rintro ⟨i, z⟩
      rw [h]
    have hz : 2 * k = 0 := by
      by_contra hn
      exact not_isOfFinOrder_of_injective_pow
        (fun m n he => orbit_injective tr hn (0, 0) (congrArg (fun x : G => x.val (0, 0)) he)) hg
    exact Or.inl fun p => by rw [tr, hz, add_zero]
  · refine Or.inr ⟨k, ?_, reflection_square h ht ho⟩
    rintro ⟨i, z⟩
    rw [h]

private lemma base_twice {g : G} (hg : Base g) : ∀ p : X, (g.val (g.val p)).1 = p.1 := by
  intro p
  rcases hg with h | ⟨k, h, _⟩
  · rw [h, h]
  · rw [h, h]
    omega

private lemma product_fourth {H : Subgroup G} (hH : (H : Set G).Finite)
    {a b : G} (ha : Base a) (hb : Base b) (hab : a * b ∈ Subgroup.normalizer (H : Set G))
    (hs : a ^ 2 ∈ H) : (a * b) ^ 4 = 1 := by
  apply fourth_of_base
  intro p
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rcases ha with h | ⟨k, h, hf, hn⟩
  · rw [h]
    rcases hb with hb | ⟨l, hb, _⟩
    · rw [hb, h, hb]
    · rw [hb, h, hb]
      omega
  rcases hb with hb | ⟨l, hb, _⟩
  · rw [h, hb, h, hb]
    omega
  have tr : Translates (a * b) (2 * k - 2 * l) := by
    intro q
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, h, hb]
    omega
  have hz := no_translation hH hab hs hf hn tr
  rw [h, hb, h, hb]
  omega

private abbrev Norm (H : Subgroup G) := Subgroup.normalizer (H : Set G)

private abbrev proj (H : Subgroup G) := QuotientGroup.mk' (H.subgroupOf (Norm H))

-- A lift has finite order because some positive power belongs to the finite subgroup.
private lemma prime_lift {H : Subgroup G} (hH : (H : Set G).Finite) (a : Norm H)
    (ha : (orderOf (proj H a)).Prime) :
    Base a.val ∧ proj H a ^ 2 = 1 ∧ a.val ^ 2 ∈ H := by
  have lift (n : ℕ) : proj H a ^ n = 1 ↔ a.val ^ n ∈ H := by
    rw [← map_pow]
    exact QuotientGroup.eq_one_iff (a ^ n)
  have : Finite H := hH.to_subtype
  let n := orderOf (proj H a)
  have hn := (lift n).mp (pow_orderOf_eq_one _)
  obtain ⟨m, hm, he⟩ := (isOfFinOrder_of_finite (⟨_, hn⟩ : H)).exists_pow_eq_one
  have hfin : IsOfFinOrder a.val := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * m, Nat.mul_pos ha.pos hm, ?_⟩
    rw [pow_mul]
    exact congrArg Subtype.val he
  have hb := base_of_finite hfin
  have h4 : proj H a ^ 4 = 1 := by
    apply (lift 4).mpr
    rw [fourth_of_base (base_twice hb)]
    exact H.one_mem
  have h2 : proj H a ^ 2 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp
      (ha.dvd_of_dvd_pow (m := 2) (n := 2) (orderOf_dvd_of_pow_eq_one h4))
  exact ⟨hb, h2, (lift 2).mp h2⟩

-- Every word in the two involutions belongs to one of two cosets.
private lemma finite_pair {D : Type} [Group D] {a b : D} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : IsOfFinOrder (a * b)) : Finite (Subgroup.closure {a, b}) := by
  let K := Subgroup.zpowers (a * b)
  have hf : (K : Set D).Finite := hab.powers_eq_zpowers ▸ hab.finite_powers
  have hk : a * b ∈ K := Subgroup.mem_zpowers _
  rw [sq] at ha hb
  have hk' : b * a ∈ K := by
    simpa only [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]
      using K.inv_mem hk
  let S := (K : Set D) ∪ (· * a) '' (K : Set D)
  have stable (x : D) (y : D) (hy : y ∈ ({a, b} : Set D)) (hx : x ∈ S) : x * y ∈ S := by
    rcases hy with rfl | (rfl : y = b)
    · rcases hx with hx | ⟨z, hz, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
      · exact Or.inl (by simpa only [mul_assoc, ha, mul_one] using hz)
    · rcases hx with hx | ⟨z, hz, rfl⟩
      · exact Or.inr ⟨x * (y * a), K.mul_mem hx hk', by simp [mul_assoc, ha]⟩
      · exact Or.inl (by rw [mul_assoc]; exact K.mul_mem hz hk)
  apply Set.Finite.to_subtype
  refine (hf.union (hf.image (· * a))).subset ?_
  intro x hx
  change x ∈ Subgroup.closure ({a, b} : Set D) at hx
  change x ∈ S
  induction hx using Subgroup.closure_induction_right with
  | one => exact Or.inl K.one_mem
  | mul_right x _ y hy ih => exact stable x y hy ih
  | mul_inv_cancel x _ y hy ih =>
    have e : y⁻¹ = y := by
      rcases hy with rfl | (rfl : y = b)
      · exact inv_eq_of_mul_eq_one_right ha
      · exact inv_eq_of_mul_eq_one_right hb
    rw [e]
    exact stable x y hy ih

private lemma biprimitive : IsBiprimitivelyFinite G := by
  intro H hH x y hx hy
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf (Norm H)) x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf (Norm H)) y
  obtain ⟨ha, ha2, hs⟩ := prime_lift hH a hx
  obtain ⟨hb, hb2, _⟩ := prime_lift hH b hy
  apply finite_pair ha2 hb2
  have h4 : (a * b) ^ 4 = 1 :=
    Subtype.ext (product_fourth hH ha hb (a * b).property hs)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, ?_⟩
  rw [← map_mul, ← map_pow, h4, map_one]

private lemma lift_fin (c : ℤ) : IsOfFinOrder (liftStep c) := by
  obtain ⟨n, hn, e⟩ := (step_fin c).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext e⟩

end Helpers

/--
Resolved false: Cherep (1987) constructs a biprimitively finite group whose elements of finite order
do not form a subgroup; since biprimitively finite groups are conjugacy biprimitively finite, this
answers both variants of 6.57, which the Kourovka Archive answers "Not always". Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.57 (V. P. Shunkov) (not read; unverified);
resolution: A. A. Cherep, The set of elements of finite order in a biprimitively finite group,
Algebra and Logic 26 (1987), 311-313 (Algebra i Logika 26, no. 4 (1987), 518-521; the Archive prints
volume 29), zbMATH review Zbl 0648.20040 (Yu. I. Merzlyakov): the author answers Problem 6.57
negatively by constructing a biprimitively finite group whose periodic elements do not form a
subgroup; Kourovka Archive, Problem 6.57: Not always (Cherep), https://doi.org/10.1007/BF01980245.
-/
public theorem biprimitivelyFinitePeriodicPartSubgroup_refuted :
    ¬ biprimitivelyFinitePeriodicPartSubgroup
    := by
  intro claim
  have ht : Translates (liftStep 1 * liftStep 0) 2 := by
    intro p
    change 2 * 1 - (2 * 0 - p.1) = p.1 + 2
    omega
  apply not_isOfFinOrder_of_injective_pow _ (claim G biprimitive _ _ (lift_fin 1) (lift_fin 0))
  intro m n he
  exact orbit_injective ht (by decide) (0, 0) (congrArg (fun x : G => x.val (0, 0)) he)

end MathlibExt.GroupTheory.BiprimitivelyFinitePeriodicPartKourovka6Problem57Wanted
