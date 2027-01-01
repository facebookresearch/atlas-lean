/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NielsenLengths.Induce
public import MathlibExt.GroupTheory.NielsenLengths.Generation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Abel

/-!
# Normalizing displacements on signed Nielsen moves

For a finite inverse-closed family, move the origin so the sum of the
displacements vanishes. In finite dimension the required linear equation
is solvable because every vector orthogonal to the range is fixed by the
family. Average the resulting origin over signed changes of basis and
rescale. In the absence of a fixed point, generation ensures that a
nontrivial move has nonzero displacement.
-/

@[expose] public noncomputable section

namespace MathlibExt.NielsenLengths

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Displacement

variable (d : Displacement G E)

/-- The identity has zero displacement. -/
@[simp] theorem one : d.vec 1 = 0 := by
  have h := d.mul 1 1
  rw [one_mul, map_one] at h
  exact (add_eq_left.mp h.symm)

/-- Applying the linear part to the inverse displacement negates the original. -/
theorem inverse (g : G) : d.act g (d.vec g⁻¹) = -d.vec g := by
  have h := d.mul g g⁻¹
  rw [mul_inv_cancel, one] at h
  exact neg_eq_of_add_eq_zero_right h.symm |>.symm

/-- The action law evaluated at a vector. -/
theorem act_mul (g h : G) (v : E) : d.act (g * h) v = d.act g (d.act h v) := by
  rw [map_mul]
  rfl

/-- Move the origin of the affine action to `v`. -/
def shift (v : E) : Displacement G E where
  act := d.act
  vec g := d.vec g + d.act g v - v
  mul g h := by rw [d.mul, d.act_mul, map_sub, map_add]; abel

/-- Multiply all translations by a real scalar, keeping the linear action. -/
def scale (r : ℝ) : Displacement G E where
  act := d.act
  vec g := r • d.vec g
  mul g h := by rw [d.mul, smul_add, map_smul]

private theorem shift_free (free : ∀ v, ∃ g, d.vec g + d.act g v ≠ v) (x v : E) :
    ∃ g, (d.shift x).vec g + (d.shift x).act g v ≠ v := by
  obtain ⟨g,h⟩ := free (x + v)
  refine ⟨g, fun e => h ?_⟩
  change d.vec g + d.act g x - x + d.act g v = v at e
  rw [map_add]
  calc
    _ = x + (d.vec g + d.act g x - x + d.act g v) := by abel
    _ = _ := by rw [e]

private theorem harmonic [FiniteDimensional ℝ E] {I : Type} [Fintype I] (s : I → G)
    (e : Equiv.Perm I) (he : ∀ i, s (e i) = (s i)⁻¹) :
    ∃ v, ∑ i, (d.shift v).vec (s i) = 0 := by
  let A : E →ₗ[ℝ] E := ∑ i, (LinearMap.id - (d.act (s i)).toLinearEquiv.toLinearMap)
  have applyA (x : E) : A x = ∑ i, (x - d.act (s i) x) := by
    unfold A
    rw [LinearMap.sum_apply]
    rfl
  have mem : ∑ i, d.vec (s i) ∈ LinearMap.range A := by
    rw [← (LinearMap.range A).orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro x hx
    have zero := (Submodule.mem_orthogonal _ _).mp hx (A x) ⟨x,rfl⟩
    rw [applyA, sum_inner] at zero
    have all : ∑ i, ‖x - d.act (s i) x‖ ^ 2 = 0 := by
      rw [← mul_zero (2 : ℝ), ← zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, inner_sub_left,
        real_inner_self_eq_norm_sq, real_inner_comm x]
      ring
    have fix (i : I) : d.act (s i) x = x := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
        ‖x - d.act (s i) x‖)).mp all i (Finset.mem_univ i)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm
    have neg : ∑ i, inner ℝ x (d.vec (s i)) = ∑ i, -inner ℝ x (d.vec (s i)) := by
      symm
      apply Fintype.sum_equiv e
      intro i
      rw [he, ← (d.act (s i)).inner_map_map x (d.vec (s i)⁻¹), d.inverse, fix, inner_neg_right]
    rw [Finset.sum_neg_distrib] at neg
    rw [inner_sum]
    linarith
  obtain ⟨v,hv⟩ := mem
  refine ⟨v, ?_⟩
  simp only [shift, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hv, applyA]
  abel

end Displacement

variable {α : Type}

/-- Extend an assignment of signed letters to both orientations. -/
def relabel (p : α → α × Bool) (x : α × Bool) :=
  if x.2 then p x.1 else ((p x.1).1, !(p x.1).2)

private theorem relabel_fst (p : α → α × Bool) (x : α × Bool) :
    (relabel p x).1 = (p x.1).1 := by unfold relabel; split <;> rfl

private theorem letter_inj : Function.Injective (letter (α := α)) := by
  classical
  have h (x : α × Bool) : (letter x).toWord = [x] := by
    rcases x with ⟨a,s⟩
    cases s <;> simp [letter, FreeGroup.toWord_inv, FreeGroup.invRev]
  intro x y eq
  simpa only [h, List.singleton_inj] using congrArg FreeGroup.toWord eq

private theorem signed_letters {g : MulAut (FreeGroup α)} (hg : Signed g) :
    ∃ p : α → α × Bool, Function.Injective (fun i => (p i).1) ∧
      ∀ i, g (letter i) = letter (relabel p i) := by
  choose p hp using hg
  have act (i : α × Bool) : g (letter i) = letter (relabel p i) := by
    rcases i with ⟨a,s⟩
    cases s <;> simp [letter, relabel, hp]
    cases (p a).2 <;> simp
  refine ⟨p, ?_, act⟩
  intro i j eq
  change (p i).1 = (p j).1 at eq
  have e : relabel p (i,true) = relabel p (j, decide ((p i).2 = (p j).2)) := by
    apply Prod.ext
    · simpa only [relabel_fst] using eq
    · cases hi : (p i).2 <;> cases hj : (p j).2 <;> simp [relabel, hi, hj]
  have h := congrArg letter e
  rw [← act, ← act] at h
  exact congrArg Prod.fst (letter_inj (g.injective h))

private theorem signed_mul {g h : MulAut (FreeGroup α)} (hg : Signed g) (hh : Signed h) :
    Signed (g * h) := by
  obtain ⟨p,_,hp⟩ := signed_letters hg
  intro i
  obtain ⟨x,e⟩ := hh i
  exact ⟨relabel p x, by rw [MulAut.mul_apply, e, hp]⟩

private theorem signed_finite [Finite α] : Finite {g : MulAut (FreeGroup α) // Signed g} := by
  classical
  apply Finite.of_injective
    (fun g : {g : MulAut (FreeGroup α) // Signed g} => (signed_letters g.property).choose)
  intro g h eq
  dsimp only at eq
  apply Subtype.ext
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro i
  change g.val (letter (i,true)) = h.val (letter (i,true))
  rw [(signed_letters g.property).choose_spec.2, (signed_letters h.property).choose_spec.2, eq]

variable [DecidableEq α]

/-- A move using the same index twice acts as the identity, for any signs. -/
theorem move_same (x y : α × Bool) (h : x.1 = y.1) : move x y = 1 := by
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro i
  change change x y (FreeGroup.of i) = FreeGroup.of i
  simp [change, h]

private theorem move_letter (x y z : α × Bool) (ne : x.1 ≠ y.1) :
    move x y (letter z) =
      if x.1 = z.1 then
        if x = z then letter z * letter y else (letter y)⁻¹ * letter z
      else letter z := by
  by_cases h : x.1 = z.1
  · rw [ite_eq_left h]
    by_cases hz : x = z
    · subst z
      rw [ite_eq_left rfl, move_self _ _ ne]
    rw [ite_eq_right hz]
    have eq : letter z = (letter x)⁻¹ := by
      rcases x with ⟨a,s⟩
      rcases z with ⟨b,t⟩
      cases s <;> cases t <;> simp_all [letter]
    rw [eq, map_inv, move_self _ _ ne, mul_inv_rev]
  · rw [ite_eq_right h]
    unfold letter
    split <;> simp [move_other _ _ _ (Ne.symm h)]

/-- A free group automorphism acting on all oriented letters by `relabel p`
with injective index map transports both letters of a
Nielsen move under conjugation. -/
theorem transport (g : MulAut (FreeGroup α)) (p : α → α × Bool)
    (inj : Function.Injective (fun i => (p i).1))
    (hg : ∀ i, g (letter i) = letter (relabel p i)) (x y : α × Bool) :
    g * move x y = move (relabel p x) (relabel p y) * g := by
  have hr : Function.Injective (relabel p) := by
    intro i j e
    exact letter_inj (g.injective (by rw [hg, hg, e]))
  by_cases h : x.1 = y.1
  · rw [move_same x y h, move_same _ _ (by rw [relabel_fst, relabel_fst, h]), mul_one, one_mul]
  have ne : (relabel p x).1 ≠ (relabel p y).1 := by
    rw [relabel_fst, relabel_fst]
    exact fun e => h (inj e)
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro i
  change g (move x y (letter (i,true))) =
    move (relabel p x) (relabel p y) (g (letter (i,true)))
  rw [move_letter _ _ _ h, hg (i,true), move_letter _ _ _ ne, relabel_fst, relabel_fst]
  simp only [
    show (p x.1).1 = (p i).1 ↔ x.1 = i from inj.eq_iff, hr.eq_iff]
  split_ifs <;> simp only [map_mul, map_inv, hg]

omit [DecidableEq α] in
/-- Two finite lists of oriented basis letters indexed by the same finite
type and having no repeated absolute index in either list can be matched by
a signed permutation of a finite alphabet, by `Equiv.Perm.exists_extending_pair`. -/
theorem match_letters [Finite α] {I : Type} [Finite I] (x y : I → α × Bool)
    (hx : Function.Injective fun i => (x i).1) (hy : Function.Injective fun i => (y i).1) :
    ∃ (g : MulAut (FreeGroup α)) (p : α → α × Bool), Signed g ∧
      Function.Injective (fun i => (p i).1) ∧ (∀ z, g (letter z) = letter (relabel p z)) ∧
      ∀ i, relabel p (x i) = y i := by
  classical
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hx hy
  let b : α → Bool := Function.extend (fun i => (x i).1)
    (fun i => decide ((x i).2 = (y i).2)) (fun _ => true)
  let p := fun a => (σ a, b a)
  have inj : Function.Injective fun i => (p i).1 := σ.injective
  obtain ⟨g,hg,sg⟩ := signedRename p inj
  refine ⟨g, p, sg, inj, ?_, ?_⟩
  · rintro ⟨a,s⟩
    change g.toMonoidHom _ = _
    rw [hg]
    cases s <;> simp [renamed, relabel, letter]
    cases (p a).2 <;> simp
  · intro i
    have eq : b (x i).1 = decide ((x i).2 = (y i).2) := hx.extend_apply _ _ _
    have ei : σ (x i).1 = (y i).1 := hσ i
    apply Prod.ext
    · rw [relabel_fst]
      exact ei
    · simp only [relabel, p, eq]
      cases (x i).2 <;> cases (y i).2 <;> rfl

variable [Fintype α]

private abbrev Pairs (α : Type) := (α × Bool) × (α × Bool)

private def step (s : Pairs α) := move s.1 s.2

private theorem harmonic_right (d : Displacement (MulAut (FreeGroup α)) E)
    (zero : ∑ s, d.vec (step s) = 0) (g : MulAut (FreeGroup α)) (hg : Signed g) :
    ∑ s, (d.vec (step s * g) - d.vec g) = 0 := by
  obtain ⟨p,inj,hp⟩ := signed_letters hg
  have inj' : Function.Injective (relabel p) := by
    intro i j h
    exact letter_inj (g.injective (by rw [hp, hp, h]))
  let σ := Equiv.ofBijective _ ⟨inj', Finite.surjective_of_injective inj'⟩
  calc
    _ = ∑ s, d.act g (d.vec (step s)) := by
      symm
      apply Fintype.sum_equiv (Equiv.prodCongr σ σ)
      intro s
      change _ = d.vec (move (relabel p s.1) (relabel p s.2) * g) - _
      rw [← transport g p inj hp, d.mul, add_sub_cancel_left]
      rfl
    _ = 0 := by rw [← map_sum, zero, map_zero]

private theorem symmetrize [FiniteDimensional ℝ E]
    (d : Displacement (MulAut (FreeGroup α)) E)
    (free : ∀ v, ∃ g, d.vec g + d.act g v ≠ v) :
    ∃ b : Displacement (MulAut (FreeGroup α)) E,
      (∀ v, ∃ g, b.vec g + b.act g v ≠ v) ∧ (∀ g, Signed g → b.vec g = 0) ∧
      ∑ s, b.vec (step s) = 0 := by
  classical
  let e : Equiv.Perm (Pairs α) := Equiv.mk
    (fun s => (s.1, s.2.1, !s.2.2)) (fun s => (s.1, s.2.1, !s.2.2))
    (by intro s; simp) (by intro s; simp)
  obtain ⟨v,hv⟩ := d.harmonic step e (fun s => (move_inv _ _).symm)
  let a := d.shift v
  let W := {g : MulAut (FreeGroup α) // Signed g}
  let : Finite W := signed_finite
  let := Fintype.ofFinite W
  have nonempty : Nonempty W := ⟨⟨1,fun i => ⟨(i,true),rfl⟩⟩⟩
  let n := Fintype.card W
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let w := (n : ℝ)⁻¹ • ∑ p : W, a.vec p.val
  have sum (x : MulAut (FreeGroup α)) :
      (n : ℝ) • (a.shift w).vec x = ∑ p : W, (a.vec (x * p.val) - a.vec p.val) := by
    have ew : (n : ℝ) • w = ∑ p : W, a.vec p.val := smul_inv_smul₀ hn _
    change (n : ℝ) • (a.vec x + a.act x w - w) = _
    rw [smul_sub, smul_add, ← map_smul, ew]
    simp only [a.mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← map_sum, Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
    rfl
  refine ⟨a.shift w, a.shift_free (d.shift_free free v) w, ?_, ?_⟩
  · intro x hx
    let f : W → W := fun p => ⟨x * p.val, signed_mul hx p.property⟩
    have inj : Function.Injective f := fun p q eq =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val eq))
    apply (smul_eq_zero.mp (show (n : ℝ) • (a.shift w).vec x = 0 from ?_)).resolve_left hn
    rw [sum, Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_bijective f ⟨inj, Finite.surjective_of_injective inj⟩ _ _ (fun _ => rfl)
  · apply (smul_eq_zero.mp (show
        (n : ℝ) • ∑ s, (a.shift w).vec (step s) = 0 from ?_)).resolve_left hn
    rw [Finset.smul_sum]
    simp_rw [sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun p _ => harmonic_right a hv _ p.property

omit [Fintype α] in
private theorem moves_nonzero [Finite α] (d : Displacement (MulAut (FreeGroup α)) E)
    (free : ∀ v, ∃ g, d.vec g + d.act g v ≠ v)
    (fixed : ∀ g, Signed g → d.vec g = 0) :
    ∃ x y, x.1 ≠ y.1 ∧ d.vec (move x y) ≠ 0 := by
  let H : Subgroup (MulAut (FreeGroup α)) :=
    { carrier := {g | d.vec g = 0}
      one_mem' := d.one
      mul_mem' := by
        intro x y hx hy
        change d.vec x = 0 at hx
        change d.vec y = 0 at hy
        change d.vec _ = 0
        rw [d.mul, hx, hy, map_zero, add_zero]
      inv_mem' := by
        intro x hx
        change d.vec x = 0 at hx
        change d.vec _ = 0
        apply (d.act x).injective
        rw [d.inverse, hx, neg_zero, map_zero] }
  by_contra! h
  obtain ⟨g,hg⟩ := free 0
  have all : H = ⊤ := eq_top_of_moves H fixed h
  have eq : d.vec g = 0 := show g ∈ H by rw [all]; exact Subgroup.mem_top _
  exact hg (by rw [eq, map_zero, add_zero])

omit [Fintype α] in
private theorem move_norm [Finite α] (d : Displacement (MulAut (FreeGroup α)) E)
    (fixed : ∀ g, Signed g → d.vec g = 0)
    (x y u v : α × Bool) (xy : x.1 ≠ y.1) (uv : u.1 ≠ v.1) :
    ‖d.vec (move x y)‖ = ‖d.vec (move u v)‖ := by
  let a := fun b : Bool => if b then x else y
  let b := fun t : Bool => if t then u else v
  have i : Function.Injective fun t => (a t).1 := by
    intro s t
    cases s <;> cases t <;> simp [a, xy, Ne.symm xy]
  have j : Function.Injective fun t => (b t).1 := by
    intro s t
    cases s <;> cases t <;> simp [b, uv, Ne.symm uv]
  obtain ⟨g,p,hg,inj,act,eq⟩ := match_letters a b i j
  have hu : relabel p x = u := eq true
  have hv : relabel p y = v := eq false
  have t := congrArg d.vec (transport g p inj act x y)
  rw [hu, hv, d.mul, d.mul, fixed _ hg, map_zero, zero_add, add_zero] at t
  rw [← t, LinearIsometryEquiv.norm_map]

/-- For a cocycle, vanishing on signed changes of basis, unit displacement
on each move at distinct indices and zero total displacement over all
ordered pairs of signed letters, including equal indices. -/
structure Normalized (d : Displacement (MulAut (FreeGroup α)) E) : Prop where
  /-- Signed changes of basis fix the origin. -/
  fixed : ∀ g, Signed g → d.vec g = 0
  /-- All moves with distinct absolute indices have unit displacement. -/
  unit : ∀ x y : α × Bool, x.1 ≠ y.1 → ‖d.vec (move x y)‖ = 1
  /-- The sum runs over ordered pairs of signed letters. -/
  zero : ∑ s : (α × Bool) × (α × Bool), d.vec (move s.1 s.2) = 0

/-- Given an affine isometric action without a common fixed point of the automorphism
group of a finite-rank free group on a finite-dimensional real inner product
space, there exists a normalized cocycle on that space. -/
theorem normalize [FiniteDimensional ℝ E] (d : Displacement (MulAut (FreeGroup α)) E)
    (free : ∀ v, ∃ g, d.vec g + d.act g v ≠ v) :
    ∃ b : Displacement (MulAut (FreeGroup α)) E, Normalized b := by
  obtain ⟨a,h,fixed,zero⟩ := symmetrize d free
  obtain ⟨x,y,xy,m⟩ := moves_nonzero a h fixed
  refine ⟨a.scale ‖a.vec (move x y)‖⁻¹, ?_, ?_, ?_⟩
  · intro g hg
    simp [Displacement.scale, fixed _ hg]
  · intro u v uv
    change ‖‖a.vec (move x y)‖⁻¹ • a.vec (move u v)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      move_norm a fixed u v x y uv xy, inv_mul_cancel₀ (norm_ne_zero_iff.mpr m)]
  · change ∑ s, ‖a.vec (move x y)‖⁻¹ • a.vec (step s) = 0
    rw [← Finset.smul_sum, zero, smul_zero]

end MathlibExt.NielsenLengths
