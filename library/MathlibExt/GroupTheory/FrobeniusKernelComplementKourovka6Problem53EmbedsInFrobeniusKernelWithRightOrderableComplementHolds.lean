/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FrobeniusGroupShared
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Right-orderable Frobenius complements (Kourovka Notebook Problem 6.53)

Every group embeds in a Frobenius kernel with any prescribed nontrivial right-orderable group
as complement. The kernel consists of group-valued functions with well-ordered support.
Right translations act on it, and well-founded recursion solves each nonidentity translation's
difference equation. The resulting semidirect product has unique kernel conjugators.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.53 (V. P.
Shunkov); resolution: V. V. Bludov, On Frobenius groups, Siberian Math. J. 38, no. 6 (1997),
1054-1056, zbMATH review Zbl 0941.20027, https://doi.org/10.1007/BF02675933.
UnsolvedMath record UM-00700395 (`KOU-6.53`), dataset ulamai/UnsolvedMath v1.8.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53Wanted

open SemidirectProduct
open scoped Pointwise
open MathlibExt.GroupTheory.FrobeniusGroupShared (IsFrobeniusGroup)

/-- Kourovka 6.53 (V. P. Shunkov), second answer in Bludov's form: for every group `K` and every
non-trivial right-orderable group `R` (some linear order invariant under right multiplication)
there is a Frobenius group whose complement is isomorphic to `R` and whose kernel contains a copy
of `K`. -/
def embedsInFrobeniusKernelWithRightOrderableComplement : Prop :=
  ∀ (K R : Type) [Group K] [Group R], Nontrivial R →
    (∃ _ : LinearOrder R, ∀ a b c : R, a ≤ b → a * c ≤ b * c) →
    ∃ (G : Type) (_ : Group G) (F H : Subgroup G), IsFrobeniusGroup F H ∧
      (∃ ι : K →* G, Function.Injective ι ∧ ι.range ≤ F) ∧ Nonempty (H ≃* R)

private lemma closure_wf {A : Type*} [LinearOrder A] (t : A → A)
    (ht : Monotone t) (hup : ∀ x, x ≤ t x) (s : Set A) (hs : s.IsWF) :
    (Set.range fun p : s × ℕ => t^[p.2] p.1.val).IsWF := by
  have hnat : (Set.univ : Set ℕ).IsPWO := Set.isPWO_univ_iff.mpr inferInstance
  have hmono : Monotone (fun p : A × ℕ => t^[p.2] p.1) := by
    intro a b hab
    apply le_trans ((ht.iterate a.2) hab.1)
    exact (monotone_nat_of_le_succ (f := fun n => t^[n] b.1) fun n => by
      rw [Function.iterate_succ_apply']
      exact hup _) hab.2
  have hw := ((hs.isPWO.prod hnat).image_of_monotoneOn (hmono.monotoneOn _)).isWF
  apply hw.mono
  rintro _ ⟨⟨x, n⟩, rfl⟩
  exact ⟨(x.val, n), ⟨x.property, Set.mem_univ _⟩, rfl⟩

private lemma iso_difference_injective {A C : Type*} [LinearOrder A] [Group C]
    (e : A ≃o A) (hne : ∀ x, e x ≠ x) :
    Function.Injective (fun u : {u : A → C // {x | u x ≠ 1}.IsWF} =>
      (fun x => u.val x * (u.val (e x))⁻¹)) := by
  intro u v huv
  let S : Set A := {x | u.val x ≠ 1} ∪ {x | v.val x ≠ 1}
  have hS : S.IsWF := u.property.union v.property
  have outside (x : A) (hx : x ∉ S) : u.val x = v.val x := by
    have hu : u.val x = 1 := by
      by_contra h
      exact hx (Or.inl h)
    have hv : v.val x = 1 := by
      by_contra h
      exact hx (Or.inr h)
    exact hu.trans hv.symm
  have agree (x : A) (hx : x ∈ S) : u.val x = v.val x := by
    refine hS.induction (P := fun x => u.val x = v.val x) hx ?_
    intro x hx ih
    have prev (y : A) (hy : y < x) : u.val y = v.val y := by
      by_cases hyS : y ∈ S
      · exact ih y hyS hy
      · exact outside y hyS
    rcases lt_or_gt_of_ne (hne x) with h | h
    · have he := congrFun huv x
      dsimp only at he
      rw [prev (e x) h] at he
      exact mul_right_cancel he
    · have hp : e.symm x < x := by
        simpa using e.symm.strictMono h
      have he := congrFun huv (e.symm x)
      dsimp only at he
      simp only [e.apply_symm_apply, prev (e.symm x) hp] at he
      exact inv_injective (mul_left_cancel he)
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ S
  · exact agree x hx
  · exact outside x hx

private lemma iso_difference_exists {A C : Type*} [LinearOrder A] [Group C]
    (e : A ≃o A) (hne : ∀ x, e x ≠ x) (f : A → C)
    (hf : {x | f x ≠ 1}.IsWF) :
    ∃ u : {u : A → C // {x | u x ≠ 1}.IsWF},
      (fun x => u.val x * (u.val (e x))⁻¹) = f := by
  classical
  let t : A → A := fun x => max (e x) (e.symm x)
  let p : A → A := fun x => min (e x) (e.symm x)
  have below (x : A) : p x < x := by
    rcases lt_or_gt_of_ne (hne x) with h | h
    · exact (min_le_left _ _).trans_lt h
    · exact (min_le_right _ _).trans_lt (by simpa using e.symm.strictMono h)
  have above (x : A) : x < t x := by
    rcases lt_or_gt_of_ne (hne x) with h | h
    · exact lt_of_lt_of_le (by simpa using e.symm.strictMono h) (le_max_right _ _)
    · exact h.trans_le (le_max_left _ _)
  have down (x : A) (h : e x < x) : p x = e x := by
    apply min_eq_left
    exact h.le.trans (by simpa using (e.symm.strictMono h).le)
  have up (x : A) (h : x < e x) : p x = e.symm x := by
    apply min_eq_right
    have hp : e.symm x ≤ x := by simpa using (e.symm.strictMono h).le
    exact hp.trans h.le
  have tdown (x : A) (h : e x < x) : t (e x) = x := by
    dsimp only [t]
    rw [e.symm_apply_apply, max_eq_right ((e.strictMono h).le.trans h.le)]
  have tup (x : A) (h : x < e x) : t x = e x := by
    apply max_eq_left
    have hp : e.symm x ≤ x := by simpa using (e.symm.strictMono h).le
    exact hp.trans h.le
  let S : Set A := {x | f x ≠ 1} ∪ e '' {x | f x ≠ 1}
  have hS : S.IsWF := hf.union
    ((hf.isPWO.image_of_monotoneOn (e.monotone.monotoneOn _)).isWF)
  let T : Set A := Set.range fun q : S × ℕ => t^[q.2] q.1.val
  have hT : T.IsWF := closure_wf t (e.monotone.max e.symm.monotone)
    (fun x => (above x).le) S hS
  have base (x : A) (hx : x ∈ S) : x ∈ T :=
    ⟨(⟨x, hx⟩, 0), rfl⟩
  have closed (x : A) (hx : x ∈ T) : t x ∈ T := by
    obtain ⟨⟨y, n⟩, rfl⟩ := hx
    exact ⟨(y, n + 1), Function.iterate_succ_apply' t n y.val⟩
  have fone (x : A) (hx : x ∉ T) : f x = 1 := by
    by_contra h
    exact hx (base x (Or.inl h))
  let d : A → C := fun x => if e x < x then f x else (f (e.symm x))⁻¹
  have done (x : A) (hx : x ∉ T) : d x = 1 := by
    dsimp only [d]
    split_ifs with h
    · exact fone x hx
    · have hp : f (e.symm x) = 1 := by
        by_contra hn
        exact hx (base x (Or.inr ⟨e.symm x, hn, e.apply_symm_apply x⟩))
      simp only [hp, inv_one]
  have hwf : WellFounded (fun x y : T => x.val < y.val) := hT
  let v : T → C := hwf.fix fun x rec => d x.val *
    if hp : p x.val ∈ T then rec ⟨p x.val, hp⟩ (below x.val) else 1
  let u : A → C := fun x => if hx : x ∈ T then v ⟨x, hx⟩ else 1
  have uone (x : A) (hx : x ∉ T) : u x = 1 := dite_eq_right hx
  have recur (x : A) : u x = d x * u (p x) := by
    by_cases hx : x ∈ T
    · dsimp only [u]
      rw [dite_eq_left hx]
      change hwf.fix _ ⟨x, hx⟩ = _
      rw [WellFounded.fix_eq]
    · have hp : p x ∉ T := by
        intro hp
        rcases lt_or_gt_of_ne (hne x) with h | h
        · exact hx (by simpa only [down x h, tdown x h] using closed (p x) hp)
        · have ht : t (p x) = x := by
            rw [up x h]
            simpa using tup (e.symm x) (by simpa using e.symm.strictMono h)
          exact hx (ht ▸ closed (p x) hp)
      rw [uone x hx, done x hx, uone (p x) hp, mul_one]
  have hu : {x | u x ≠ 1}.IsWF := hT.mono fun x hx => by
    by_contra h
    exact hx (uone x h)
  refine ⟨⟨u, hu⟩, funext fun x => ?_⟩
  change u x * (u (e x))⁻¹ = f x
  rcases lt_or_gt_of_ne (hne x) with h | h
  · have hr := recur x
    rw [down x h] at hr
    dsimp only [d] at hr
    rw [ite_eq_left h] at hr
    rw [hr, mul_assoc, mul_inv_cancel, mul_one]
  · have hr := recur (e x)
    rw [up (e x) (e.strictMono h), e.symm_apply_apply] at hr
    dsimp only [d] at hr
    rw [ite_eq_right (not_lt_of_ge (e.strictMono h).le), e.symm_apply_apply] at hr
    rw [hr, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

private def orderedSupport (R C : Type*) [LinearOrder R] [Group C] : Subgroup (R → C) where
  carrier := {f | {x | f x ≠ 1}.IsWF}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg
    apply (hf.union hg).mono
    intro x hx
    by_contra hn
    have hf₁ : f x = 1 := by
      by_contra h
      exact hn (Or.inl h)
    have hg₁ : g x = 1 := by
      by_contra h
      exact hn (Or.inr h)
    exact hx (by simp [hf₁, hg₁])
  inv_mem' := by
    intro f hf
    apply hf.mono
    intro x hx h
    exact hx (by simp [h])

private def reindex {R C : Type*} [LinearOrder R] [Group C]
    (e : R ≃o R) (f : orderedSupport R C) : orderedSupport R C :=
  ⟨fun x => f.val (e x),
    ((f.property.isPWO.image_of_monotoneOn (e.symm.monotone.monotoneOn _)).isWF).mono
      (fun x hx => ⟨e x, hx, e.symm_apply_apply x⟩)⟩

private def rightAction {R C : Type*} [Group R] [LinearOrder R] [Group C]
    [MulRightMono R] : R →* MulAut (orderedSupport R C) where
  toFun c :=
    { toFun := reindex (OrderIso.mulRight c)
      invFun := reindex (OrderIso.mulRight c⁻¹)
      left_inv := fun f => Subtype.ext (funext fun x => by
        change f.val ((x * c⁻¹) * c) = f.val x
        simp)
      right_inv := fun f => Subtype.ext (funext fun x => by
        change f.val ((x * c) * c⁻¹) = f.val x
        simp)
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val (x * 1) = f.val x
    rw [mul_one]
  map_mul' a b := by
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val (x * (a * b)) = f.val ((x * a) * b)
    rw [mul_assoc]

private lemma right_difference_bijective {R C : Type*} [Group R] [LinearOrder R] [Group C]
    [MulRightMono R] {c : R} (hc : c ≠ 1) :
    Function.Bijective (fun u : orderedSupport R C => u * (rightAction c u)⁻¹) := by
  have hne (x : R) : OrderIso.mulRight c x ≠ x := by
    change x * c ≠ x
    exact fun h => hc ((mul_left_cancel (h.trans (mul_one x).symm)))
  constructor
  · intro u v h
    exact iso_difference_injective (OrderIso.mulRight c) hne (congrArg Subtype.val h)
  · intro f
    obtain ⟨u, hu⟩ := iso_difference_exists (OrderIso.mulRight c) hne f.val f.property
    exact ⟨u, Subtype.ext hu⟩

private def coordinateHom {R C : Type*} [LinearOrder R] [Group C] (x : R) :
    C →* orderedSupport R C :=
  (MonoidHom.mulSingle (fun _ : R => C) x).codRestrict (orderedSupport R C) fun c =>
    Set.isWF_singleton.mono fun y hy => by
      by_contra hn
      apply hy
      rw [MonoidHom.mulSingle_apply]
      exact Pi.mulSingle_eq_of_ne (M := fun _ : R => C) hn c

private lemma coordinateHom_injective {R C : Type*} [LinearOrder R] [Group C] (x : R) :
    Function.Injective (coordinateHom (C := C) x) := by
  intro a b h
  exact Pi.mulSingle_injective x (congrArg Subtype.val h)

private lemma action_frobenius {A R : Type*} [Group A] [Group R]
    [Nontrivial A] [Nontrivial R] (φ : R →* MulAut A)
    (hd : ∀ r : R, r ≠ 1 → Function.Bijective (fun a : A => a * (φ r a)⁻¹)) :
    IsFrobeniusGroup (rightHom : A ⋊[φ] R →* R).ker
      (inr : R →* A ⋊[φ] R).range ∧
      Nonempty ((inr : R →* A ⋊[φ] R).range ≃* R) := by
  let F := (rightHom : A ⋊[φ] R →* R).ker
  let H := (inr : R →* A ⋊[φ] R).range
  have memF (g : A ⋊[φ] R) : g ∈ F ↔ g.right = 1 := Iff.rfl
  have memH (g : A ⋊[φ] R) : g ∈ H ↔ g.left = 1 := by
    constructor
    · rintro ⟨r, rfl⟩
      rfl
    · intro h
      exact ⟨g.right, SemidirectProduct.ext h.symm rfl⟩
  let lift (a : A) : F := ⟨inl a, rfl⟩
  have lift_left (x : F) : lift x.val.left = x := by
    apply Subtype.ext
    exact SemidirectProduct.ext rfl ((memF _).mp x.property).symm
  constructor
  · apply IsFrobeniusGroup.of_unique_kernel_conjugator (MonoidHom.normal_ker _)
    · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
      · refine disjoint_iff_inf_le.mpr fun g hg => ?_
        exact Subgroup.mem_bot.mpr (SemidirectProduct.ext ((memH g).mp hg.2)
          ((memF g).mp hg.1))
      · apply Set.eq_univ_of_forall
        intro g
        exact Set.mem_mul.mpr ⟨inl g.left, (lift g.left).property, inr g.right,
          ⟨g.right, rfl⟩, inl_left_mul_inr_right g⟩
    · rw [Subgroup.ne_bot_iff_exists_ne_one]
      obtain ⟨a, ha⟩ := exists_ne (1 : A)
      exact ⟨lift a, fun h => ha (congrArg (fun x : F => x.val.left) h)⟩
    · rw [Subgroup.ne_bot_iff_exists_ne_one]
      obtain ⟨r, hr⟩ := exists_ne (1 : R)
      exact ⟨⟨inr r, ⟨r, rfl⟩⟩, fun h => hr (congrArg (fun x : H => x.val.right) h)⟩
    · intro g hg
      have hr : g.right ≠ 1 := fun h => hg ((memF _).mpr h)
      obtain ⟨a, ha⟩ := (hd g.right hr).2 g.left
      have conjugates (b : A) :
          (lift b : A ⋊[φ] R)⁻¹ * g * (lift b : A ⋊[φ] R) ∈ H ↔
            b * (φ g.right b)⁻¹ = g.left := by
        change (inl b : A ⋊[φ] R)⁻¹ * g * inl b ∈ H ↔ _
        rw [memH, ← map_inv, mul_left, mul_left, mul_right, left_inl, right_inl,
          map_one, MulAut.one_apply, one_mul, mul_assoc, inv_mul_eq_iff_eq_mul, mul_one,
          mul_inv_eq_iff_eq_mul, eq_comm, left_inl]
      refine ⟨lift a, (conjugates a).mpr ha, fun x hx => ?_⟩
      have he : x.val.left = a := (hd g.right hr).1
        (((conjugates _).mp (lift_left x ▸ hx)).trans ha.symm)
      rw [← lift_left x, he]
  · exact ⟨(MonoidHom.ofInjective (inr_injective (φ := φ))).symm⟩

/--
Resolved true: Bludov (1997) proves that every group embeds into the kernel of a Frobenius group
whose complement is any prescribed non-trivial right-ordered group; in particular every non-trivial
right-orderable group is a Frobenius complement, the second answer of the Kourovka Archive to 6.53.
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.53 (V. P.
Shunkov); resolution: V. V. Bludov, On Frobenius groups, Siberian Math. J. 38, no. 6 (1997),
1054-1056, zbMATH review Zbl 0941.20027: (1) every group embeds in the kernel of some Frobenius
group; (2) under such embedding, the complement can be chosen to be any right-ordered group;
Kourovka Archive, Problem 6.53: every group can be embedded into the kernel of a Frobenius group,
and every right-orderable group can be a complement in a Frobenius group (Bludov),
https://doi.org/10.1007/BF02675933.
-/
public theorem embedsInFrobeniusKernelWithRightOrderableComplement_holds :
    embedsInFrobeniusKernelWithRightOrderableComplement := by
  intro K R _ _ hR ho
  let : Nontrivial R := hR
  obtain ⟨ord, hr⟩ := ho
  let : LinearOrder R := ord
  let : MulRightMono R := ⟨fun c a b h => hr a b c h⟩
  let C := K × R
  let φ : R →* MulAut (orderedSupport R C) := rightAction
  let G := orderedSupport R C ⋊[φ] R
  let : Nontrivial (orderedSupport R C) :=
    (coordinateHom_injective (C := C) (1 : R)).nontrivial
  obtain ⟨hF, hH⟩ := action_frobenius φ (fun r hn => right_difference_bijective hn)
  let ι : K →* G := inl.comp ((coordinateHom (C := C) (1 : R)).comp (MonoidHom.inl K R))
  refine ⟨G, inferInstance, rightHom.ker, inr.range, hF, ⟨ι,
    inl_injective.comp ((coordinateHom_injective (1 : R)).comp
      (fun _ _ h => congrArg Prod.fst h)), ?_⟩, hH⟩
  rintro _ ⟨k, rfl⟩
  exact rightHom_inl _

end MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53Wanted
