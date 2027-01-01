/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Solvable
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Finitely presented soluble groups of torsion length greater than two

This module proves `existsFinitelyPresentedSolubleTorsionLengthGtTwo_holds`, using the
length-three case of the construction in I. J. Leary and A. Minasyan,
*A note on torsion length and torsion subgroups*, arXiv:2112.14546v3, §2.3.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SolubleTorsionLengthKourovka19Problem23Wanted

/-- **Torsion series.** For a group $G$, the torsion series of Chiodo and Vyas is the sequence of
subgroups $\mathrm{Tor}_i(G)$ of $G$ defined by $\mathrm{Tor}_0(G) = 1$, the trivial subgroup,
and, for each $i$, $\mathrm{Tor}_{i+1}(G)$ is the normal closure in $G$ of the set of elements $g$
such that $g^n \in \mathrm{Tor}_i(G)$ for some integer $n > 0$.

This is the preimage of $\mathrm{Tor}_1(G / \mathrm{Tor}_i(G))$, the normal closure of the torsion
elements of $G / \mathrm{Tor}_i(G)$, since normal closures commute with the quotient map and
$\mathrm{Tor}_i(G)$ lies in that set. -/
def torsionSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊥
  | i + 1 => Subgroup.normalClosure {g | ∃ n : ℕ, 0 < n ∧ g ^ n ∈ torsionSeries G i}

/-- **Torsion length greater than two.** A group $G$ has torsion length greater than $2$ when
$G / \mathrm{Tor}_2(G)$ is not torsion-free, where $\mathrm{Tor}_2(G)$ is the second term of the
torsion series of $G$: some element $g \in G$ outside $\mathrm{Tor}_2(G)$ has a power $g^n$ with
$n > 0$ in $\mathrm{Tor}_2(G)$.

Then $G / \mathrm{Tor}_1(G)$ is not torsion-free either, so neither $1$ nor $2$ is the torsion
length of $G$. -/
def TorsionLengthGtTwo (G : Type*) [Group G] : Prop :=
  ∃ g : G, g ∉ torsionSeries G 2 ∧ ∃ n : ℕ, 0 < n ∧ g ^ n ∈ torsionSeries G 2

/-- **Kourovka Problem 19.23 (Chiodo–Vyas), finitely presented form.** The statement that there is
a finitely presented soluble group $G$ of torsion length greater than $2$, that is, such that
$G / \mathrm{Tor}_2(G)$ is not torsion-free, where $\mathrm{Tor}_2(G)$ is the second term of the
torsion series of $G$. -/
def existsFinitelyPresentedSolubleTorsionLengthGtTwo : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Group.IsSolvable G ∧
    TorsionLengthGtTwo G

section Helpers

open SemidirectProduct

variable {A B D : Type*} [Group A] [Group B] [Group D]

private theorem semidirectSolvable [Group.IsSolvable A] [Group.IsSolvable B]
    (φ : B →* MulAut A) : Group.IsSolvable (A ⋊[φ] B) :=
  Group.isSolvable_of_ker_le_range inl rightHom range_inl_eq_ker_rightHom.ge

private theorem finitePresentationGens [Group.IsFinitelyPresented A] :
    ∃ S : Set A, S.Finite ∧ Subgroup.closure S = ⊤ := by
  obtain ⟨_, f, hf, -⟩ := Group.IsFinitelyPresented.out (G := A)
  let : Group.FG A := Group.fg_of_surjective hf
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp ‹Group.FG A›
  exact ⟨S, S.finite_toSet, hS⟩

/-- The finite cross-relations in the coproduct suffice to impose the semidirect action. -/
private theorem semidirectFP [Group.IsFinitelyPresented A] [Group.IsFinitelyPresented B]
    (φ : B →* MulAut A) : Group.IsFinitelyPresented (A ⋊[φ] B) := by
  obtain ⟨S, hS, hSgen⟩ := finitePresentationGens (A := A)
  obtain ⟨T, hT, hTgen⟩ := finitePresentationGens (A := B)
  let i : A →* Monoid.Coprod A B := Monoid.Coprod.inl
  let j : B →* Monoid.Coprod A B := Monoid.Coprod.inr
  let rel (p : A × B) := j p.2 * i p.1 * (j p.2)⁻¹ * (i (φ p.2 p.1))⁻¹
  let R := Subgroup.normalClosure (rel '' (S ×ˢ T))
  let q := QuotientGroup.mk' R
  let f : A →* A ⋊[φ] B := inl
  let g : B →* A ⋊[φ] B := inr
  let π := Monoid.Coprod.lift f g
  have hπ (a : A) (b : B) : π (rel (a, b)) = 1 := by
    simp [rel, i, j, π, f, g, inl_aut, map_inv]
  have hR : R ≤ π.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨a, b⟩, -, rfl⟩
    exact hπ a b
  let i' := q.comp i
  let j' := q.comp j
  have hgen (b : B) (hb : b ∈ T) :
      i'.comp (φ b).toMonoidHom = (MulAut.conj (j' b)).toMonoidHom.comp i' := by
    apply MonoidHom.eq_of_eqOn_dense hSgen
    intro a ha
    have h : q (rel (a, b)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨(a, b), ⟨ha, hb⟩, rfl⟩)
    change i' (φ b a) = j' b * i' a * (j' b)⁻¹
    symm
    apply mul_inv_eq_one.mp
    simpa only [rel, map_mul, map_inv, i', j', MonoidHom.comp_apply] using h
  have hact (b : B) :
      i'.comp (φ b).toMonoidHom = (MulAut.conj (j' b)).toMonoidHom.comp i' := by
    have hb : b ∈ Subgroup.closure T := hTgen.symm ▸ Subgroup.mem_top b
    refine Subgroup.closure_induction hgen ?_ ?_ ?_ hb
    · ext a
      simp
    · intro x y _ _ hx hy
      have hx' (a : A) : i' (φ x a) = MulAut.conj (j' x) (i' a) := DFunLike.congr_fun hx a
      have hy' (a : A) : i' (φ y a) = MulAut.conj (j' y) (i' a) := DFunLike.congr_fun hy a
      apply MonoidHom.ext
      intro a
      change i' (φ (x * y) a) = MulAut.conj (j' (x * y)) (i' a)
      rw [map_mul, MulAut.mul_apply, hx', hy', map_mul, map_mul, MulAut.mul_apply]
    · intro x _ hx
      have hx' (a : A) : i' (φ x a) = MulAut.conj (j' x) (i' a) := DFunLike.congr_fun hx a
      apply MonoidHom.ext
      intro a
      change i' (φ x⁻¹ a) = MulAut.conj (j' x⁻¹) (i' a)
      apply (MulAut.conj (j' x)).injective
      rw [← hx', map_inv φ, MulAut.apply_inv_self, map_inv j', map_inv, MulAut.apply_inv_self]
  let forward := QuotientGroup.lift R π hR
  let backward := SemidirectProduct.lift i' j' hact
  have hleft (a : A) : forward (q (i a)) = f a := by
    change (QuotientGroup.lift R π hR) ((QuotientGroup.mk' R) (i a)) = f a
    exact QuotientGroup.lift_quot_mk R hR _
  have hright (b : B) : forward (q (j b)) = g b := by
    change (QuotientGroup.lift R π hR) ((QuotientGroup.mk' R) (j b)) = g b
    exact QuotientGroup.lift_quot_mk R hR _
  have h₁ : backward.comp forward = MonoidHom.id _ := by
    apply QuotientGroup.monoidHom_ext
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext
      intro a
      change backward (forward (q (i a))) = q (i a)
      rw [hleft]
      exact lift_inl _ _ _ _
    · apply MonoidHom.ext
      intro b
      change backward (forward (q (j b))) = q (j b)
      rw [hright]
      exact lift_inr _ _ _ _
  have h₂ : forward.comp backward = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · apply MonoidHom.ext
      intro a
      change forward (lift i' j' hact (inl a)) = f a
      rw [lift_inl]
      exact hleft a
    · apply MonoidHom.ext
      intro b
      change forward (lift i' j' hact (inr b)) = g b
      rw [lift_inr]
      exact hright b
  let : Group.IsFinitelyPresented ((Monoid.Coprod A B) ⧸ R) :=
    Group.IsFinitelyPresented.quotient R ⟨_, (hS.prod hT).image rel, rfl⟩
  exact Group.IsFinitelyPresented.equiv (MonoidHom.toMulEquiv forward backward h₁ h₂)

-- A group of order two acts by any chosen involution.
private abbrev C₂ := Multiplicative (ZMod 2)

private def flip : C₂ := Multiplicative.ofAdd 1

private theorem eq_one_or_flip (c : C₂) : c = 1 ∨ c = flip :=
  (by decide : ∀ c : C₂, c = 1 ∨ c = flip) c

private theorem flip_ne_one : flip ≠ 1 := by decide

private theorem flip_mul_flip : flip * flip = 1 := by decide

private theorem two_inv (c : C₂) : c⁻¹ = c :=
  (by decide : ∀ c : C₂, c⁻¹ = c) c

private def involutionAction (e : MulAut A) (he : e * e = 1) : C₂ →* MulAut A where
  toFun c := if c = 1 then 1 else e
  map_one' := ite_eq_left rfl
  map_mul' c d := by
    rcases eq_one_or_flip c with rfl | rfl <;> rcases eq_one_or_flip d with rfl | rfl <;>
      simp [flip_ne_one, flip_mul_flip, he]

private theorem involutionAction_flip (e : MulAut A) (he : e * e = 1) :
    involutionAction e he flip = e := by
  change (if flip = 1 then 1 else e) = e
  rw [ite_eq_right flip_ne_one]

private abbrev Z := Multiplicative ℤ

private def parityZ : Z →* C₂ := (Int.castAddHom (ZMod 2)).toMultiplicative

private def inversion : MulAut Z where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

private theorem inversion_sq : inversion * inversion = 1 := by
  apply MulEquiv.ext
  exact inv_inv

private def kleinAction : Z →* MulAut Z :=
  (involutionAction inversion inversion_sq).comp parityZ

private abbrev Klein := Z ⋊[kleinAction] Z

private def a : Klein := inl (Multiplicative.ofAdd 1)

private def s : Klein := inr (Multiplicative.ofAdd 1)

private theorem klein_conj : s * a * s⁻¹ = a⁻¹ := by
  rw [s, a, ← map_inv, ← inl_aut, ← map_inv]
  rfl

private theorem torsion_of_right_eq_one {φ : B →* MulAut A} [IsMulTorsionFree A]
    {x : A ⋊[φ] B} (hx : IsOfFinOrder x) (hr : x.right = 1) : x = 1 := by
  have hleft : inl x.left = x := by simpa [hr] using inl_left_mul_inr_right x
  have h : IsOfFinOrder x.left := by
    obtain ⟨n, hn, hpow⟩ := hx.exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, inl_injective (φ := φ) ?_⟩
    rw [map_pow, hleft, hpow, map_one]
  rw [← hleft, h.eq_one', map_one]

private instance : IsMulTorsionFree Klein :=
  IsMulTorsionFree.of_not_isOfFinOrder fun _ hne hx =>
    hne (torsion_of_right_eq_one hx (rightHom.isOfFinOrder hx).eq_one')

private def parityKlein : Klein →* C₂ where
  toFun x := parityZ x.left
  map_one' := map_one parityZ
  map_mul' x y := by
    simp only [mul_left, map_mul]
    congr 1
    change parityZ (involutionAction inversion inversion_sq (parityZ x.right) y.left) = _
    rcases eq_one_or_flip (parityZ x.right) with h | h
    · rw [h, map_one, MulAut.one_apply]
    · rw [h, involutionAction_flip]
      exact (map_inv parityZ y.left).trans (two_inv _)

private abbrev Base := Klein × Klein

private def swapEquiv : MulAut Base := MulEquiv.prodComm (M := Klein) (N := Klein)

private def swapAction : C₂ →* MulAut Base :=
  involutionAction swapEquiv (by apply MulEquiv.ext; intro x; rfl)

private theorem swapAction_flip (u v : Klein) : swapAction flip (u, v) = (v, u) := by
  rw [swapAction, involutionAction_flip]
  rfl

private abbrev Wreath := Base ⋊[swapAction] C₂

private def parityWreath : Wreath →* C₂ where
  toFun x := parityKlein x.left.1 * parityKlein x.left.2
  map_one' := by simp
  map_mul' x y := by
    have h (b : C₂) (u v : Klein) :
        parityKlein (swapAction b (u, v)).1 * parityKlein (swapAction b (u, v)).2 =
          parityKlein u * parityKlein v := by
      rcases eq_one_or_flip b with rfl | rfl
      · rw [map_one, MulAut.one_apply]
      · rw [swapAction_flip, mul_comm]
    rcases y with ⟨⟨u, v⟩, c⟩
    simp only [mul_left, Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_mul_mul_comm, h]

private theorem parityWreath_torsion {w : Wreath} (hw : IsOfFinOrder w) :
    parityWreath w = 1 := by
  rcases eq_one_or_flip w.right with h | h
  · rw [torsion_of_right_eq_one hw h, map_one]
  · have hs : w ^ 2 = 1 := torsion_of_right_eq_one hw.pow (by
      simp [pow_two, h, flip_mul_flip])
    have he := congrArg (fun x : Wreath => x.left.1) hs
    rw [pow_two] at he
    change (w * w).left.1 = 1 at he
    have hswap : swapAction flip w.left = (w.left.2, w.left.1) :=
      swapAction_flip w.left.1 w.left.2
    rw [mul_left, h, hswap] at he
    change w.left.1 * w.left.2 = 1 at he
    change parityKlein w.left.1 * parityKlein w.left.2 = 1
    rw [← map_mul, he, map_one]

private def exampleAction : Wreath →* MulAut Base := swapAction.comp parityWreath

private abbrev ExampleGroup := Base ⋊[exampleAction] Wreath

private def project : ExampleGroup →* Wreath :=
  SemidirectProduct.map (MonoidHom.id Base) parityWreath (fun _ => rfl)

private theorem project_torsion {x : ExampleGroup} (hx : IsOfFinOrder x) : project x = 1 := by
  have hr : parityWreath x.right = 1 := parityWreath_torsion (rightHom.isOfFinOrder hx)
  have hact : exampleAction x.right = 1 := by simp [exampleAction, hr]
  have hp (n : ℕ) : (x ^ n).left = x.left ^ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_left, hact, MulAut.one_apply, ih, pow_succ']
  obtain ⟨n, hn, hn'⟩ := hx.exists_pow_eq_one
  have hl : x.left = 1 := (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, (hp n).symm.trans (congrArg SemidirectProduct.left hn')⟩).eq_one'
  exact SemidirectProduct.ext hl hr

private instance (n : ℕ) : (torsionSeries A n).Normal := by
  cases n <;> unfold torsionSeries <;> infer_instance

private theorem series_one_le_ker (f : A →* B)
    (hf : ∀ {x : A}, IsOfFinOrder x → f x = 1) : torsionSeries A 1 ≤ f.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro x ⟨n, hn, hx⟩
  exact hf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subgroup.mem_bot.mp hx⟩)

private theorem series_two_le_comap (f : A →* B) (hf : torsionSeries A 1 ≤ f.ker) :
    torsionSeries A 2 ≤ (torsionSeries B 1).comap f := by
  apply Subgroup.normalClosure_le_normal
  rintro x ⟨n, hn, hx⟩
  apply Subgroup.subset_normalClosure
  refine ⟨n, hn, Subgroup.mem_bot.mpr ?_⟩
  rw [← map_pow]
  exact hf hx

private theorem map_series_one (f : A →* B) {x : A} (hx : x ∈ torsionSeries A 1) :
    f x ∈ torsionSeries B 1 := by
  suffices torsionSeries A 1 ≤ (torsionSeries B 1).comap f by exact this hx
  apply Subgroup.normalClosure_le_normal
  rintro y ⟨n, hn, hy⟩
  apply Subgroup.subset_normalClosure
  exact ⟨n, hn, Subgroup.mem_bot.mpr (by rw [← map_pow, Subgroup.mem_bot.mp hy, map_one])⟩

private theorem mem_series_one_of_sq {x : A} (h : x ^ 2 = 1) : x ∈ torsionSeries A 1 :=
  Subgroup.subset_normalClosure ⟨2, Nat.zero_lt_two, Subgroup.mem_bot.mpr h⟩

-- In any quotient in which the swapping element dies, the two copies of a coincide.
-- Conjugating this common image by the first copy of s both fixes and inverts it.
private theorem square_killed_by_swap {φ : B →* MulAut Base}
    (f : (Base ⋊[φ] B) →* D) (b : B) (he : φ b (a, 1) = (1, a))
    (hb : f (inr b) = 1) : f (inl (a, 1) ^ 2) = 1 := by
  have hswap : f (inl (1, a)) = f (inl (a, 1)) := by
    rw [← he, inl_aut, map_mul, map_mul, map_inv inr, map_inv f, hb, one_mul, inv_one, mul_one]
  let i : Base →* D := f.comp inl
  have hc : i (s, 1) * i (1, a) * (i (s, 1))⁻¹ = i (1, a) := by
    rw [← map_inv, ← map_mul, ← map_mul]
    exact congrArg i (Prod.ext (by simp) (by simp))
  have hi : i (s, 1) * i (a, 1) * (i (s, 1))⁻¹ = (i (a, 1))⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]
    exact congrArg i (Prod.ext klein_conj (by simp))
  change i (1, a) = i (a, 1) at hswap
  rw [hswap, hi] at hc
  rw [map_pow, pow_two]
  change i (a, 1) * i (a, 1) = 1
  calc
    i (a, 1) * i (a, 1) = i (a, 1) * (i (a, 1))⁻¹ :=
      congrArg (i (a, 1) * ·) hc.symm
    _ = 1 := mul_inv_cancel _

private def generatorWreath : Wreath := inl (a, 1)

private theorem generatorWreath_parity : parityWreath generatorWreath = flip := by
  change parityKlein a * parityKlein 1 = flip
  rw [map_one, mul_one]
  rfl

private theorem generatorWreath_sq : generatorWreath ^ 2 ∈ torsionSeries Wreath 1 := by
  let q := QuotientGroup.mk' (torsionSeries Wreath 1)
  have hx : q (inr flip) = 1 := (QuotientGroup.eq_one_iff _).2
    (mem_series_one_of_sq (by rw [← map_pow, pow_two, flip_mul_flip, map_one]))
  exact (QuotientGroup.eq_one_iff _).1 (square_killed_by_swap q flip (by
    simpa only [one_mul] using swapAction_flip a 1) hx)

private theorem exampleTorsionLength : TorsionLengthGtTwo ExampleGroup := by
  let x : ExampleGroup := inl (a, 1)
  let y : ExampleGroup := inr generatorWreath
  refine ⟨x, ?_, 2, Nat.zero_lt_two, ?_⟩
  · intro hx
    have h : project x ∈ torsionSeries Wreath 1 :=
      series_two_le_comap project (series_one_le_ker project project_torsion) hx
    have hx' : project x = generatorWreath := rfl
    rw [hx'] at h
    have he : parityWreath generatorWreath = 1 :=
      series_one_le_ker parityWreath parityWreath_torsion h
    exact flip_ne_one (generatorWreath_parity.symm.trans he)
  · have hy : y ∈ torsionSeries ExampleGroup 2 := by
      apply Subgroup.subset_normalClosure
      exact ⟨2, Nat.zero_lt_two, by
        rw [show y ^ 2 = inr (generatorWreath ^ 2) from (map_pow _ _ _).symm]
        exact map_series_one inr generatorWreath_sq⟩
    let q := QuotientGroup.mk' (torsionSeries ExampleGroup 2)
    exact (QuotientGroup.eq_one_iff _).1
      (square_killed_by_swap q generatorWreath (by
        change swapAction (parityWreath generatorWreath) (a, 1) = (1, a)
        rw [generatorWreath_parity, swapAction_flip]) ((QuotientGroup.eq_one_iff _).2 hy))

private theorem exampleSolvable : Group.IsSolvable ExampleGroup := by
  let : Group.IsSolvable Klein := semidirectSolvable kleinAction
  let : Group.IsSolvable Wreath := semidirectSolvable swapAction
  exact semidirectSolvable exampleAction

private instance : Group.IsFinitelyPresented ExampleGroup := by
  let : Group.IsFinitelyPresented Klein := semidirectFP kleinAction
  let : Group.IsFinitelyPresented Base :=
    Group.IsFinitelyPresented.equiv
      (SemidirectProduct.mulEquivProd (N := Klein) (G := Klein))
      (h := semidirectFP 1)
  let : Group.IsFinitelyPresented Wreath := semidirectFP swapAction
  exact semidirectFP exampleAction

end Helpers

/--
Resolved true: the Kourovka Archive answers 19.23 "Yes, such groups exist"; Leary and Minasyan
(Theorem 2.14) construct polycyclic groups, which are finitely presented and soluble, of every
torsion length `n ≥ 1`, in particular of torsion length `3`. Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 19.23 (M. Chiodo, R. Vyas) (not read; unverified); resolution: I. J. Leary and
A. Minasyan, A note on torsion length and torsion subgroups, J. Group Theory 26 (2023), no. 4,
741-750 (arXiv:2112.14546), Theorem 2.14: for every integer n ≥ 1 there is a polycyclic group of
torsion length n (their torsion length counts G₀ = G, G_{n+1} = G_n / Tor(G_n) from 0 and agrees
with the Notebook's for n ≥ 1); Kourovka Archive, Problem 19.23: Yes, such groups exist,
https://arxiv.org/abs/2112.14546.
-/
public theorem existsFinitelyPresentedSolubleTorsionLengthGtTwo_holds :
    existsFinitelyPresentedSolubleTorsionLengthGtTwo
    := by
  exact ⟨ExampleGroup, inferInstance, inferInstance, exampleSolvable, exampleTorsionLength⟩

end MathlibExt.GroupTheory.SolubleTorsionLengthKourovka19Problem23Wanted
