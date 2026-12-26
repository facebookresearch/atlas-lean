/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmenableGroup
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
import MathlibExt.GroupTheory.AmenableLargeGrowthRateKourovka15Problem4
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Linarith

/-!
# Involutions on diagonals of a wreath product

The level `n` of a switch of slope `a` acts at position `a * n`. Two shifted diagonals of
unequal slopes meet at most once. This makes the height kernel locally finite, while allowing
a short commutator to act at one prescribed site.
-/

namespace DiagonalSwitch

open Filter Multiplicative RegularWreathProduct
open MathlibExt.GroupTheory.AmenableLargeGrowthRateKourovka15Problem4Wanted

open scoped IsMulCommutative in
private theorem finite_involutions {G : Type} [Group G] (s : Set G) (hs : s.Finite)
    (hc : s.Pairwise Commute) (hi : ∀ x ∈ s, x ^ 2 = 1) : Finite (Subgroup.closure s) := by
  let := Subgroup.isMulCommutative_closure hc
  let : Group.FG (Subgroup.closure s) :=
    (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr ⟨s, rfl, hs⟩)
  apply CommGroup.finite_of_fg_isMulTorsion
  rintro ⟨x, hx⟩
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨2, by decide, Subtype.ext ?_⟩
  change x ^ 2 = 1
  induction hx using Subgroup.closure_induction with
  | mem a ha => exact hi a ha
  | one => simp
  | mul a b ha hb ia ib =>
    have h : Commute a b := congrArg Subtype.val
      (mul_comm (⟨a, ha⟩ : Subgroup.closure s) ⟨b, hb⟩)
    rw [h.mul_pow, ia, ib, one_mul]
  | inv a _ ih => rw [inv_pow, ih, inv_one]

-- Forget the finitely many exceptional sites, retaining their values as a separate finite tuple.
private theorem finite_kernel_part {G I : Type} {P : I → Type} [Group G] [∀ i, Group (P i)]
    [∀ i, Finite (P i)] (e : G →* ∀ i, P i) (he : Function.Injective e)
    (hc : ∀ g h, ∀ᶠ i in cofinite, Commute (e g i) (e h i))
    (hi : ∀ g, ∀ᶠ i in cofinite, e g i ^ 2 = 1) (K : Finset G) :
    Finite (Subgroup.closure (K : Set G)) := by
  let good (i : I) := ∀ g ∈ K, e g i ^ 2 = 1 ∧ ∀ h ∈ K, Commute (e g i) (e h i)
  have hgood : ∀ᶠ i in cofinite, good i :=
    (eventually_all_finset K).mpr fun g _ =>
      (hi g).and ((eventually_all_finset K).mpr fun h _ => hc g h)
  let : Fintype {i // ¬good i} := (eventually_cofinite.mp hgood).fintype
  let f : G →* ∀ i : {i // good i}, P i.val :=
    { toFun := fun g i => e g i.val
      map_one' := by funext i; simp
      map_mul' := by intros; funext i; simp }
  let L := Subgroup.closure (f '' (K : Set G))
  have hL : Finite L := by
    apply finite_involutions _ (K.finite_toSet.image f)
    · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ _
      exact funext fun i => (i.property g hg).2 h hh
    · rintro _ ⟨g, hg, rfl⟩
      exact funext fun i => (i.property g hg).1
  let proj (g : Subgroup.closure (K : Set G)) : L × (∀ i : {i // ¬good i}, P i.val) :=
    (⟨f g, by rw [show L = _ from (f.map_closure (K : Set G)).symm]; exact ⟨g, g.2, rfl⟩⟩,
      fun i => e g i.val)
  apply Finite.of_injective proj
  intro g h hgh
  apply Subtype.ext
  apply he
  funext i
  by_cases h : good i
  · exact congrFun (congrArg (fun z => (Prod.fst z : L).val) hgh) ⟨i, h⟩
  · exact congrFun (congrArg Prod.snd hgh) ⟨i, h⟩

private abbrev Z := Multiplicative ℤ
private abbrev W (D : ℕ → Type) := (∀ n, D n) ≀ᵣ Z

variable {D : ℕ → Type} [∀ n, Group (D n)] {ι : Type}
    (a : ι → ℕ) (p : ι → ∀ n, D n)

private def row (i : ι) (b : Z) (x : Z × ℕ) : D x.2 :=
  if x.1.toAdd = b.toAdd + (a i : ℤ) * x.2 then p i x.2 else 1

private def switch (i : ι) : W D := ⟨fun k n => row a p i 1 (k, n), 1⟩

private def shift : W D := inl (ofAdd 1)

private def group : Subgroup (W D) :=
  Subgroup.closure (insert shift (Set.range (switch a p)))

private def rows : Subgroup (Z → ∀ n, D n) :=
  Subgroup.closure {f | ∃ i b, f = fun k n => row a p i b (k, n)}

private theorem left_mem (g : W D) (hg : g ∈ group a p) : g.left ∈ rows a p := by
  have hr (i : ι) (b : Z) : (fun k n => row a p i 1 (b⁻¹ * k, n)) ∈ rows a p := by
    refine Subgroup.subset_closure ⟨i, b, ?_⟩
    funext k n
    simp only [row, toAdd_mul, toAdd_inv, toAdd_one, zero_add, neg_add_eq_iff_eq_add]
  induction hg using Subgroup.closure_induction_right with
  | one => exact (rows a p).one_mem
  | mul_right x _ y hy ih =>
    apply (rows a p).mul_mem ih
    rcases hy with rfl | ⟨i, rfl⟩
    · exact (rows a p).one_mem
    · exact hr i x.right
  | mul_inv_cancel x _ y hy ih =>
    apply (rows a p).mul_mem ih
    rcases hy with rfl | ⟨i, rfl⟩
    · simp only [inv_left, Pi.inv_apply, shift, left_inl, Pi.one_apply, inv_one]
      exact (rows a p).one_mem
    · convert (rows a p).inv_mem (hr i x.right) using 1
      funext k n
      simp [switch]

private theorem row_commute (ha : Function.Injective a) (i j : ι) (b c : Z) :
    ∀ᶠ x in cofinite, Commute (row a p i b x) (row a p j c x) := by
  by_cases hij : i = j
  · subst j
    exact Eventually.of_forall fun x => by
      unfold row
      split <;> split <;> simp [Commute, SemiconjBy]
  have hn : (a i : ℤ) - a j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne hij)
  apply eventually_cofinite.mpr
  have aux (x : Z × ℕ) (hx : ¬Commute (row a p i b x) (row a p j c x)) :
      x.1.toAdd = b.toAdd + (a i : ℤ) * x.2 ∧ x.1.toAdd = c.toAdd + (a j : ℤ) * x.2 := by
    unfold row at hx
    split at hx <;> split at hx <;> simp_all [Commute, SemiconjBy]
  apply Set.Subsingleton.finite
  intro x hx y hy
  obtain ⟨hx₁, hx₂⟩ := aux x hx
  obtain ⟨hy₁, hy₂⟩ := aux y hy
  have hxy : x.2 = y.2 := by
    have he : ((a i : ℤ) - a j) * x.2 = ((a i : ℤ) - a j) * y.2 := by linarith
    exact_mod_cast mul_left_cancel₀ hn he
  exact Prod.ext (toAdd.injective (by rw [hx₁, hy₁, hxy])) hxy

private theorem rows_commute (ha : Function.Injective a) (f g : Z → ∀ n, D n)
    (hf : f ∈ rows a p) (hg : g ∈ rows a p) :
    ∀ᶠ x : Z × ℕ in cofinite, Commute (f x.1 x.2) (g x.1 x.2) := by
  induction hf using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨i, b, rfl⟩ := hf
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨j, c, rfl⟩ := hg
      exact row_commute a p ha i j b c
    | one => exact Eventually.of_forall fun _ => Commute.one_right _
    | mul _ _ _ _ h k => exact (h.and k).mono fun _ ht => ht.1.mul_right ht.2
    | inv _ _ h => exact h.mono fun _ ht => ht.inv_right
  | one => exact Eventually.of_forall fun _ => Commute.one_left _
  | mul _ _ _ _ h k => exact (h.and k).mono fun _ ht => ht.1.mul_left ht.2
  | inv _ _ h => exact h.mono fun _ ht => ht.inv_left

private theorem rows_sq (ha : Function.Injective a) (hp : ∀ i n, p i n ^ 2 = 1)
    (f : Z → ∀ n, D n) (hf : f ∈ rows a p) : ∀ᶠ x : Z × ℕ in cofinite, f x.1 x.2 ^ 2 = 1 := by
  induction hf using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨i, b, rfl⟩ := hf
    exact Eventually.of_forall fun x => by dsimp [row]; split <;> simp [hp]
  | one => simp
  | mul f g hf hg h k =>
    filter_upwards [h, k, rows_commute a p ha f g hf hg] with x hx kx hc
    simp only [Pi.mul_apply, hc.mul_pow, hx, kx, one_mul]
  | inv _ _ h =>
    filter_upwards [h] with x hx
    simp only [Pi.inv_apply, inv_pow, hx, inv_one]

private theorem amenable [∀ n, Finite (D n)] (ha : Function.Injective a)
    (hp : ∀ i n, p i n ^ 2 = 1) : IsAmenable (group a p) := by
  let z := rightHom.comp (group a p).subtype
  let t : group a p := ⟨shift, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  apply folner_of_locallyFinite_kernel z t rfl
  let e : z.ker →* ∀ x : Z × ℕ, D x.2 :=
    { toFun := fun g x => g.val.val.left x.1 x.2
      map_one' := rfl
      map_mul' := by
        intro g h
        have hg : g.val.val.right = 1 := g.property
        funext x
        change _ * h.val.val.left (g.val.val.right⁻¹ * x.1) x.2 = _
        rw [hg, inv_one, one_mul]
        rfl }
  refine finite_kernel_part e ?_ (fun g h => rows_commute a p ha _ _
    (left_mem a p _ g.val.property) (left_mem a p _ h.val.property))
    (fun g => rows_sq a p ha hp _ (left_mem a p _ g.val.property))
  intro g h he
  exact Subtype.ext (Subtype.ext (RegularWreathProduct.ext
    (funext fun k => funext fun n => congrFun he (k, n))
    ((show g.val.val.right = 1 from g.property).trans
      (show h.val.val.right = 1 from h.property).symm)))

private def site (n : ℕ) : D n →* W D where
  toFun d := ⟨Pi.mulSingle 1 (Pi.mulSingle n d), 1⟩
  map_one' := by simp; rfl
  map_mul' x y := by
    apply RegularWreathProduct.ext
    · simp [Pi.mulSingle_mul]
    · simp

private theorem site_inj (n : ℕ) : Function.Injective (site (D := D) n) := by
  intro d e h
  simpa [site] using congrArg (fun g : W D => g.left 1 n) h

private def meet (n : ℕ) (i : ι) : W D :=
  (shift ^ (a i * n))⁻¹ * switch a p i * shift ^ (a i * n)

private theorem meet_left (n : ℕ) (i : ι) (k : Z) (m : ℕ) :
    (meet a p n i).left k m =
      if k.toAdd = (a i : ℤ) * (m - (n : ℤ)) then p i m else 1 := by
  simp only [meet, shift, ← map_pow, mul_left, inv_left, mul_right, inv_right, left_inl,
    right_inl, switch, Pi.mul_apply, Pi.one_apply, inv_inv, inv_one, mul_one, one_mul]
  have he : ((ofAdd (1 : ℤ)) ^ (a i * n)).toAdd = (a i : ℤ) * n := by
    change (a i * n) • (1 : ℤ) = _
    simp
  simp only [row, inv_inv, toAdd_mul, he, toAdd_one, zero_add, mul_sub, add_comm ((a i : ℤ) * n),
    eq_sub_iff_add_eq]

private theorem meet_right (n : ℕ) (i : ι) : (meet a p n i).right = 1 := by
  simp [meet, switch]

private theorem isolate (ha : Function.Injective a) (n : ℕ) (i j : ι) (hij : i ≠ j) :
    let x := meet a p n i
    let y := meet a p n j
    x * y * x⁻¹ * y⁻¹ = site n (p i n * p j n * (p i n)⁻¹ * (p j n)⁻¹) := by
  dsimp only
  apply RegularWreathProduct.ext
  · funext k m
    simp only [mul_left, Pi.mul_apply, mul_right, inv_right, meet_right, mul_one, inv_one,
      one_mul, inv_left, Pi.inv_apply, meet_left, site, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases hm : m = n
    · subst m
      by_cases hk : k = 1
      · simp [hk]
      · have hz : k.toAdd ≠ 0 := fun h => hk (toAdd.injective h)
        simp [Pi.mulSingle_eq_of_ne hk, hz]
    · have hn : (m : ℤ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
      have hne : (a i : ℤ) * (m - (n : ℤ)) ≠ (a j : ℤ) * (m - (n : ℤ)) :=
        fun he => ha.ne hij (by exact_mod_cast mul_right_cancel₀ hn he)
      rw [Pi.mulSingle_apply]
      have hz : (if k = 1 then Pi.mulSingle n (p i n * p j n * (p i n)⁻¹ * (p j n)⁻¹)
          else (1 : ∀ n, D n)) m = 1 := by
        split <;> simp [Pi.mulSingle_eq_of_ne hm]
      rw [hz]
      by_cases h : k.toAdd = (a i : ℤ) * (m - (n : ℤ))
      · simp [h, hne]
      · simp [h]
  · simp [meet_right, site]

private def short {G : Type} [Group G] (S : Finset G) (g : G) (n : ℕ) : Prop :=
  ∀ x, ∃ w : (SimpleGraph.mulCayley (S : Set G)).Walk x (x * g), w.length ≤ n

section
variable {G : Type} [Group G] {S : Finset G} {g h : G} {m n : ℕ}

private theorem short_gen (hg : g ∈ S) : short S g 1 := by
  intro x
  by_cases hx : x = x * g
  · rw [← hx]; exact ⟨.nil, by simp⟩
  · exact ⟨.cons ((SimpleGraph.mulCayley_adj' _ _ _).mpr ⟨hx, g, hg, .inl rfl⟩) .nil, by simp⟩

private theorem short.mul (hg : short S g m) (hh : short S h n) : short S (g * h) (m + n) := by
  intro x
  obtain ⟨u, hu⟩ := hg x
  obtain ⟨v, hv⟩ := hh (x * g)
  rw [← mul_assoc]
  exact ⟨u.append v, by rw [SimpleGraph.Walk.length_append]; omega⟩

private theorem short.inv (hg : short S g m) : short S g⁻¹ m := by
  intro x
  have h := hg (x * g⁻¹)
  rw [inv_mul_cancel_right] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hw⟩

private theorem short.pow (hg : short S g 1) (n : ℕ) : short S (g ^ n) n := by
  induction n with
  | zero => rw [pow_zero]; intro x; rw [mul_one]; exact ⟨.nil, le_rfl⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hg

end

/-- Given at most sixteen families of involutions in finite groups `D n`, one amenable group
with at most seventeen generators contains copies of subgroups of every `D n` for `n ≥ 1`.
These subgroups contain all pairwise commutators of the involutions, with displacement at most
`128 * n` in the ambient Cayley graph. -/
public theorem exists_group [∀ n, Finite (D n)] [Fintype ι] (hι : Fintype.card ι ≤ 16)
    (hp : ∀ i n, p i n ^ 2 = 1) :
    ∃ (G : Type) (_ : Group G) (S : Finset G), Subgroup.closure (S : Set G) = ⊤ ∧
      IsAmenable G ∧ S.card ≤ 17 ∧ ∀ n : ℕ, 0 < n →
      ∃ (H : Subgroup (D n)) (e : H →* G), Function.Injective e ∧
        ∀ i j, i ≠ j → ∃ g : H, g.val = p i n * p j n * (p i n)⁻¹ * (p j n)⁻¹ ∧
          ∀ x, (SimpleGraph.mulCayley (S : Set G)).dist x (x * e g) ≤ 128 * n := by
  classical
  let slope (i : ι) := (Fintype.equivFin ι i).val
  have ha : Function.Injective slope := fun _ _ h => (Fintype.equivFin ι).injective (Fin.ext h)
  let G := group slope p
  let t : G := ⟨shift, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let s (i : ι) : G := ⟨switch slope p i, Subgroup.subset_closure (.inr ⟨i, rfl⟩)⟩
  let S := insert t (Finset.univ.image s)
  refine ⟨G, inferInstance, S, ?_, amenable slope p ha hp, ?_, ?_⟩
  · apply Subgroup.map_injective G.subtype_injective
    rw [MonoidHom.map_closure]
    have he : G.subtype '' (S : Set G) = insert shift (Set.range (switch slope p)) := by
      simp [S, s, t, ← Set.range_comp']
    rw [he]
    exact (show G = Subgroup.map G.subtype ⊤ by ext x; simp)
  · have h := Finset.card_image_le (f := s) (s := Finset.univ)
    have hk := Finset.card_insert_le t (Finset.univ.image s)
    rw [Finset.card_univ] at h
    unfold S
    omega
  intro n hn
  let H := G.comap (site n)
  let e : H →* G := ((site n).comp H.subtype).codRestrict G fun g => g.property
  refine ⟨H, e, fun _ _ h => Subtype.ext (site_inj n (congrArg Subtype.val h)), ?_⟩
  intro i j hij
  let u (k : ι) := (t ^ (slope k * n))⁻¹ * s k * t ^ (slope k * n)
  have hu (k : ι) : short S (u k) (slope k * n + 1 + slope k * n) := by
    have ht := (short_gen (show t ∈ S by simp [S])).pow (slope k * n)
    exact (ht.inv.mul (short_gen (by simp [S]))).mul ht
  let w := u i * u j * (u i)⁻¹ * (u j)⁻¹
  let d := p i n * p j n * (p i n)⁻¹ * (p j n)⁻¹
  have hw : w.val = site n d := isolate slope p ha n i j hij
  let g : H := ⟨d, show site n d ∈ G from hw ▸ w.property⟩
  refine ⟨g, rfl, fun x => ?_⟩
  rw [show e g = w from Subtype.ext hw.symm]
  obtain ⟨v, hv⟩ := (((hu i).mul (hu j)).mul (hu i).inv).mul (hu j).inv x
  apply (SimpleGraph.dist_le v).trans
  have hs (k : ι) : slope k * n ≤ 15 * n :=
    Nat.mul_le_mul_right n (by have := (Fintype.equivFin ι k).isLt; unfold slope; omega)
  have := hs i
  have := hs j
  omega

end DiagonalSwitch
