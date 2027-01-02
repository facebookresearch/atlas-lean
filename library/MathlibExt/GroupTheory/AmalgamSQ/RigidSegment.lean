/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.RigidChord
public import MathlibExt.GroupTheory.AmalgamSQ.Galleries
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Finding a rigid segment by minimizing the stabilizer

Consider a semigroup of moves whose products concatenate geodesically.
Minimize the size of the two-endpoint stabilizer, a subgroup of the finite
stabilizer at the origin. Extending the segment cannot shrink the stabilizer
further. An extension by another copy shows that the move normalizes the
stabilizer. Inserting any other move between the copies proves the same for
every move in the semigroup.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

open MulAction Subgroup

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V}
    {o : V} {p q g : G} {P : Set G}

private theorem fixes_between (e : T.Isometric G) {x y z : V}
    (hx : g • x = x) (hz : g • z = z) (h : T.On x y z) : g • y = y := by
  have hu := h.smul e g
  rw [hx, hz] at hu
  exact hu.unique h (by simpa only [hx] using e g x y)

/-- Suppose a group acts by isometries with finite stabilizer at the origin.
Take a semigroup of moves displacing the origin and concatenating geodesically.
If no nontrivial subgroup of the stabilizer is normalized by all the moves,
one can prepend a move to any given one to obtain a rigid chord. -/
theorem rigid_extension (e : T.Isometric G) (hfin : Finite (stabilizer G o))
    (mul : ∀ ⦃a b⦄, a ∈ P → b ∈ P → a * b ∈ P)
    (pos : ∀ ⦃a⦄, a ∈ P → 0 < T.dist o (a • o))
    (straight : ∀ ⦃a b⦄, a ∈ P → b ∈ P → T.On o (a • o) ((a * b) • o))
    (hn : ∀ K : Subgroup G, K ≤ stabilizer G o → P ⊆ ↑(normalizer (K : Set G)) → K = ⊥)
    (hq : q ∈ P) : ∃ p ∈ P, RigidChord T o (p * q) := by
  let S (a : G) := stabilizer G o ⊓ stabilizer G (a • o)
  obtain ⟨a, ha, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ P)
    (fun a => Nat.card (S a)) ⟨q, hq⟩
  have hS : S a ≤ stabilizer G o := inf_le_left
  have : Finite (S a) := Finite.of_injective (Subgroup.inclusion hS)
    (Subgroup.inclusion_injective hS)
  have same (b : G) (hb : b ∈ P) : S (a * b) = S a := by
    have hle : S (a * b) ≤ S a := by
      intro g hg
      exact ⟨hg.1, fixes_between e hg.1 hg.2 (straight ha hb)⟩
    exact Subgroup.eq_of_le_of_card_ge hle (hmin (mul ha hb) (Subgroup.card_le_of_le hle))
  have norm (u : G) (hu : u ∈ P) (hu' : S (u * a) = S a) : u ∈ normalizer (S a : Set G) := by
    rw [← Subgroup.inv_mem_iff]
    apply Subgroup.mem_normalizer_fintype
    intro g hg
    rw [inv_inv]
    have hg' : g ∈ S (u * a) := hu'.symm ▸ (show g ∈ S a from hg)
    have h1 := fixes_between e hg'.1 hg'.2 (straight hu ha)
    have h2 : g • (u * a) • o = (u * a) • o := hg'.2
    rw [mul_smul] at h2
    change _ ∈ S a
    unfold S
    rw [Subgroup.mem_inf]
    constructor
    · rw [mem_stabilizer_iff, mul_smul, mul_smul, h1, inv_smul_smul]
    · rw [mem_stabilizer_iff, mul_smul, mul_smul, h2, inv_smul_smul]
  have hbot : S a = ⊥ := by
    apply hn _ hS
    intro b hb
    have na := norm a ha (same _ ha)
    have nab := norm (a * b) (mul ha hb) (by rw [mul_assoc]; exact same _ (mul hb ha))
    change b ∈ normalizer (S a : Set G)
    simpa only [inv_mul_cancel_left] using (normalizer (S a : Set G)).mul_mem
      ((normalizer (S a : Set G)).inv_mem na) nab
  refine ⟨a, ha, e, pos (mul ha hq), ?_, ?_⟩
  · have h := (straight (mul ha hq) (mul ha hq)).smul e (a * q)⁻¹
    rw [inv_smul_smul, mul_smul (a * q), inv_smul_smul] at h
    exact h
  · intro g h1 h2
    have hg : g ∈ S (a * q) := ⟨h1, h2⟩
    rwa [same q hq, hbot, Subgroup.mem_bot] at hg

namespace Turns

variable {F : Turns V (Fin 2)} {H : Subgroup G}

/-- Isometries of the system of turns preserving both types. -/
def Preserves (F : Turns V (Fin 2)) (G : Type*) [Group G] [MulAction G V] : Prop :=
  ∀ (g : G) ⦃x i y⦄, F.step x i y → F.step (g • x) i (g • y)

theorem Preserves.iso (h : F.Preserves G) (c : F.Connected) (ac : F.Acyclic) :
    (c.tree ac).Isometric G :=
  fun g => c.map_dist ac _ id Function.injective_id (h g)

/-- Ordinary moves with a gallery starting in the second factor and ending
in the first. -/
def positive (F : Turns V (Fin 2)) (H : Subgroup G) (o : V) : Set G :=
  {a | a ∈ H ∧ ∃ n, F.Gallery o 1 (a • o) 0 n}

variable (h : F.Preserves G)
include h

theorem pair_mem (hp : p ∈ H) (hq : q ∈ H) (a : F.step o 1 (p • o)) (b : F.step o 0 (q • o)) :
    p * q ∈ F.positive H o := by
  refine ⟨H.mul_mem hp hq, 2, ?_⟩
  rw [mul_smul]
  exact .cons a (by decide) (.one (h p b))

private theorem concatenate (hp : p ∈ F.positive H o) (hq : q ∈ F.positive H o)
    (c : F.Connected) (ac : F.Acyclic) :
    p * q ∈ F.positive H o ∧ (c.tree ac).On o (p • o) ((p * q) • o) := by
  obtain ⟨hp, n, a⟩ := hp
  obtain ⟨hq, m, b⟩ := hq
  have t := b.map (p • ·) id Function.injective_id (h p)
  have g := a.append t (by decide)
  unfold positive
  simp only [Set.mem_ofPred_eq, mul_smul]
  refine ⟨⟨H.mul_mem hp hq, _, g⟩, ?_⟩
  exact (c.dist_eq ac g).trans (congrArg₂ Nat.add (c.dist_eq ac a) (c.dist_eq ac t)).symm

/-- Suppose the action preserves a connected acyclic system of turns. Let `H` contain
moves of both types at `o`, and suppose its positive moves normalize no nontrivial
subgroup of the finite stabilizer of `o`. There is a rigid periodic line through
`o` with translation in `H` and preceding point `a⁻¹ • o` for the given type-zero
move `a`. -/
theorem model (c : F.Connected) (ac : F.Acyclic) (hfin : Finite (stabilizer G o))
    (hn : ∀ K : Subgroup G, K ≤ stabilizer G o → F.positive H o ⊆ ↑(normalizer (K : Set G)) → K = ⊥)
    {a b : G} (ha : a ∈ H) (hb : b ∈ H) (hA : F.step o 0 (a • o)) (hB : F.step o 1 (b • o)) :
    ∃ L, ∃ D : Model (c.tree ac) G L, D.move ∈ H ∧ D.path 0 = o ∧ D.path (-1) = a⁻¹ • o := by
  have iso := h.iso c ac
  have pos : ∀ ⦃g⦄, g ∈ F.positive H o → 0 < (c.tree ac).dist o (g • o) := by
    rintro g ⟨_, n, p⟩
    exact Nat.lt_of_lt_of_eq p.pos (c.dist_eq ac p).symm
  obtain ⟨u, hu, d⟩ := rigid_extension iso hfin
    (fun _ _ h1 h2 => (concatenate h h1 h2 c ac).1) pos
    (fun _ _ h1 h2 => (concatenate h h1 h2 c ac).2) hn (pair_mem h hb ha hB hA)
  obtain ⟨M, hm, hx, ht⟩ := d.model
  refine ⟨_, M, hm.symm ▸ H.mul_mem hu.1 (H.mul_mem hb ha), hx, ?_⟩
  obtain ⟨_, n, t⟩ := hu
  have g := t.append (Gallery.one (h u hB)) (by decide)
  have r := g.append (Gallery.one (h u (h b hA))) (by decide)
  have hr : (c.tree ac).On o (u • b • o) ((u * (b * a)) • o) := by
    rw [mul_smul, mul_smul b]
    exact (c.dist_eq ac r).trans (congrArg₂ Nat.add (c.dist_eq ac g)
      (c.dist_eq ac (.one (h u (h b hA))))).symm
  have he := hr.symm.smul iso (u * (b * a))⁻¹
  rw [inv_smul_smul, mul_inv_rev, mul_inv_rev, mul_smul _ u⁻¹, inv_smul_smul,
    mul_smul a⁻¹, inv_smul_smul] at he
  rw [mul_inv_rev, mul_inv_rev] at ht
  apply ht.unique he
  have hd : (c.tree ac).dist o (a • o) = 1 := c.dist_eq ac (.one hA)
  have hd' := iso a⁻¹ o (a • o)
  rw [inv_smul_smul, hd, (c.tree ac).symm] at hd'
  have hh := M.line.dist 0 (-1)
  rw [hx] at hh
  exact hh.trans hd'.symm

end Turns
end MathlibExt.GroupTheory.AmalgamSQ
