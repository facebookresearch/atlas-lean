/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Nat.Periodic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Algebraically closed groups (Kourovka Notebook Problem 1.2)

Kourovka Notebook, Archive of Solved Problems, Problem 1.2 (L. A. Bokut'): an equation over a group
`G` in the unknowns `x₁, …, xₙ` is `v(x₁, …, xₙ) = 1`, where `v` is an element of the free product
`R = G * F` with the free group `F` on `x₁, …, xₙ`, not conjugate in `R` to any element of `G`. `G`
is algebraically closed if every equation over `G` has a solution in `G`. Do there exist
algebraically closed groups?

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.2 (L. A.
Bokut'). UnsolvedMath record UM-00700002 (`KOU-1.2`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The free product is `Monoid.Coprod G (FreeGroup (Fin n))` and a solution `x : Fin n → G` is
evaluated by the homomorphism that is the identity on `G`; the definition quantifies over every
number `n` of unknowns. `G` is required to be nontrivial: the trivial group satisfies the
definition, since every equation over it has the solution `x = 1`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AlgebraicallyClosedGroupKourovka1Problem2Wanted

/-- `G` is algebraically closed in the sense of Kourovka 1.2: every equation `v(x₁, …, xₙ) = 1` over
`G`, where `v` is an element of the free product `G * F_n` not conjugate in `G * F_n` to an element
of `G`, has a solution in `G`. -/
def IsAlgebraicallyClosedGroup (G : Type) [Group G] : Prop :=
  ∀ (n : ℕ) (v : Monoid.Coprod G (FreeGroup (Fin n))),
    (∀ g : G, ¬ IsConj v (Monoid.Coprod.inl g)) →
      ∃ x : Fin n → G, Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) v = 1

/-- Kourovka 1.2 (L. A. Bokut'): there is a nontrivial algebraically closed group. -/
def existsAlgebraicallyClosedGroup : Prop :=
  ∃ (G : Type) (_ : Group G), Nontrivial G ∧ IsAlgebraicallyClosedGroup G

end MathlibExt.GroupTheory.AlgebraicallyClosedGroupKourovka1Problem2Wanted

end

namespace MathlibExt.GroupTheory.AlgebraicallyClosedGroupKourovka1Problem2Wanted

open Function

/-! ### Words and the paths they read in a set with an action -/

section Words

variable {G ι P X : Type*} [Group G] [Group P] [MulAction P X]

/-- The inverse of a letter, that is, of an unknown with an exponent `1` (`true`) or `-1`
(`false`). -/
private def invLetter (a : ι × Bool) : ι × Bool := (a.1, !a.2)

private theorem invLetter_invLetter (a : ι × Bool) : invLetter (invLetter a) = a := by
  simp [invLetter]

private theorem invLetter_ne (a : ι × Bool) : invLetter a ≠ a := fun h => by
  have := congrArg Prod.snd h
  simp [invLetter] at this

/-- The value of a letter when the unknowns take the values `t`. -/
private def letterValue (t : ι → P) (a : ι × Bool) : P := bif a.2 then t a.1 else (t a.1)⁻¹

/-- The translation from the start of a step reading the letter `a` to the origin of the edge it
crosses; the edge of the unknown `j` with origin `x` goes from `x` to `t j • x`. -/
private def originShift (t : ι → P) (a : ι × Bool) : P := bif a.2 then 1 else (t a.1)⁻¹

private theorem originShift_invLetter (t : ι → P) (a : ι × Bool) :
    originShift t (invLetter a) * letterValue t a = originShift t a := by
  rcases a with ⟨i, _ | _⟩ <;> simp [originShift, invLetter, letterValue]

/-- An infinite word, read from right to left: its `n`-th syllable is the coefficient `coeff n`
followed by the letter `letter n`. -/
private structure Word (G ι : Type*) where
  /-- The coefficients. -/
  coeff : ℕ → G
  /-- The letters. -/
  letter : ℕ → ι × Bool

/-- The word `w` has minimal period `k` and is cyclically reduced. -/
private structure Word.IsCyclic (w : Word G ι) (k : ℕ) : Prop where
  pos : 0 < k
  coeff_add : ∀ n, w.coeff (n + k) = w.coeff n
  letter_add : ∀ n, w.letter (n + k) = w.letter n
  reduced : ∀ n, w.coeff (n + 1) = 1 → w.letter (n + 1) ≠ invLetter (w.letter n)
  dvd : ∀ d, 0 < d → (∀ n, w.coeff (n + d) = w.coeff n) →
    (∀ n, w.letter (n + d) = w.letter n) → k ∣ d

/-- The value of the first `n` syllables of `w`, for coefficients embedded by `i` and unknowns with
values `t`. -/
private def value (i : G →* P) (t : ι → P) (w : Word G ι) : ℕ → P
  | 0 => 1
  | n + 1 => letterValue t (w.letter n) * i (w.coeff n) * value i t w n

variable (i : G →* P) (t : ι → P) (w : Word G ι)

private theorem value_add_of_periodic {k : ℕ} (hg : ∀ n, w.coeff (n + k) = w.coeff n)
    (hl : ∀ n, w.letter (n + k) = w.letter n) (n : ℕ) :
    value i t w (n + k) = value i t w n * value i t w k := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by ring, value, value, hg, hl, ih]
    simp only [mul_assoc]

/-- The translation from the start of the path to the origin of the edge crossed at step `n`. -/
private def edgeOrigin (n : ℕ) : P :=
  originShift t (w.letter n) * i (w.coeff n) * value i t w n

private theorem edgeOrigin_eq (n : ℕ) :
    edgeOrigin i t w n = originShift t (invLetter (w.letter n)) * value i t w (n + 1) := by
  rw [edgeOrigin, value, ← originShift_invLetter t (w.letter n)]
  simp only [mul_assoc]

/-- The edge crossed at step `n` by the path that starts at `x` and reads `w`. -/
private def edge (n : ℕ) (x : X) : X × ι := (edgeOrigin i t w n • x, (w.letter n).1)

/-- The vertex of a point: its orbit under the coefficient group. -/
private def vertex (x : X) : MulAction.orbitRel.Quotient i.range X := Quotient.mk'' x

/-- The half-edge by which the path from `x` starts its step `n`; `true` marks the half at the
origin of the edge. -/
private def startHalf (x : X) (n : ℕ) : (X × ι) × Bool := (edge i t w n x, (w.letter n).2)

/-- The half-edge by which the path from `x` ends its step `n`. -/
private def endHalf (x : X) (n : ℕ) : (X × ι) × Bool := (edge i t w n x, !(w.letter n).2)

/-- The vertex to which a half-edge is attached. -/
private def foot (e : (X × ι) × Bool) : MulAction.orbitRel.Quotient i.range X :=
  bif e.2 then vertex i e.1.1 else vertex i (t e.1.2 • e.1.1)

/-- The coefficients act freely on the orbit of `x`. -/
private def IsFreeAt (x : X) : Prop := ∀ a : G, i a • x = x → a = 1

variable {i t w}

private theorem vertex_eq_iff {x y : X} : vertex i x = vertex i y ↔ ∃ a : G, i a • y = x := by
  rw [vertex, vertex, Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨⟨_, a, ha⟩, h⟩ => ⟨a, by subst ha; exact h⟩, fun ⟨a, h⟩ => ⟨⟨_, a, rfl⟩, h⟩⟩

private theorem vertex_smul (a : G) (x : X) : vertex i (i a • x) = vertex i x :=
  vertex_eq_iff.2 ⟨a, rfl⟩

private theorem vertex_out (o : MulAction.orbitRel.Quotient i.range X) : vertex i o.out = o :=
  Quotient.out_eq' o

private theorem IsFreeAt.of_vertex_eq {x y : X} (h : vertex i x = vertex i y)
    (hy : IsFreeAt i y) : IsFreeAt i x := by
  obtain ⟨a, rfl⟩ := vertex_eq_iff.1 h
  intro b hb
  have h1 := hy (a⁻¹ * b * a) (by
    rw [map_mul, map_mul, mul_smul, mul_smul, hb, map_inv, inv_smul_smul])
  rw [show b = a * (a⁻¹ * b * a) * a⁻¹ by group, h1]
  group

private theorem IsFreeAt.smul_inj {x : X} (h : IsFreeAt i x) {a b : G} (hab : i a • x = i b • x) :
    a = b := by
  have := h (b⁻¹ * a) (by rw [map_mul, mul_smul, hab, map_inv, inv_smul_smul])
  exact (inv_mul_eq_one.1 this).symm

private theorem foot_startHalf (x : X) (n : ℕ) :
    foot i t (startHalf i t w x n) = vertex i (value i t w n • x) := by
  rcases h : w.letter n with ⟨a, _ | _⟩
  · simp only [foot, startHalf, edge, edgeOrigin, h, originShift, Bool.cond_false]
    rw [smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul, vertex_smul]
  · simp only [foot, startHalf, edge, edgeOrigin, h, originShift, Bool.cond_true, one_mul]
    rw [mul_smul, vertex_smul]

private theorem foot_endHalf (x : X) (n : ℕ) :
    foot i t (endHalf i t w x n) = vertex i (value i t w (n + 1) • x) := by
  rcases h : w.letter n with ⟨a, _ | _⟩
  · simp [foot, endHalf, edge, edgeOrigin, value, h, originShift, letterValue]
  · simp only [foot, endHalf, edge, edgeOrigin, value, h, originShift, letterValue,
      Bool.cond_true, one_mul, Bool.not_true, Bool.cond_false]
    rw [smul_smul, mul_assoc]

namespace Word.IsCyclic

variable {k : ℕ}

private theorem value_add (hw : w.IsCyclic k) (n : ℕ) :
    value i t w (n + k) = value i t w n * value i t w k :=
  value_add_of_periodic i t w hw.coeff_add hw.letter_add n

private theorem edgeOrigin_add (hw : w.IsCyclic k) (n : ℕ) :
    edgeOrigin i t w (n + k) = edgeOrigin i t w n * value i t w k := by
  rw [edgeOrigin, edgeOrigin, hw.coeff_add, hw.letter_add, hw.value_add]
  simp only [mul_assoc]

private theorem value_smul_mod (hw : w.IsCyclic k) {x : X} (hx : value i t w k • x = x) (n : ℕ) :
    value i t w (n % k) • x = value i t w n • x := by
  have h : Periodic (fun n => value i t w n • x) k := fun n => by
    simp only [hw.value_add, mul_smul, hx]
  exact h.map_mod_nat n

private theorem edge_mod (hw : w.IsCyclic k) {x : X} (hx : value i t w k • x = x) (n : ℕ) :
    edge i t w (n % k) x = edge i t w n x := by
  have h : Periodic (fun n => edge i t w n x) k := fun n => by
    simp only [edge, hw.letter_add, hw.edgeOrigin_add, mul_smul, hx]
  exact h.map_mod_nat n

end Word.IsCyclic

end Words

/-! ### Cochains that vanish along closed paths -/

section Rigid

variable {G ι P X : Type*} [Group G] [Group P] [MulAction P X]
variable (i : G →* P) (t : ι → P) (w : Word G ι)

/-- The exponent of a letter. -/
private def letterSign (a : ι × Bool) : ℚ := bif a.2 then 1 else -1

/-- The value of the cochain `(f, m)` along the path of length `k` that starts at `x` and reads
`w`. Its values are `f` on the edges, and `m` times the reference cochain `c` on the
coefficients. -/
private def pathSum (c : G → X → ℚ) (k : ℕ) (x : X) (f : X × ι → ℚ)
    (m : MulAction.orbitRel.Quotient i.range X → ℚ) : ℚ :=
  ∑ n ∈ Finset.range k, (m (vertex i (value i t w n • x)) * c (w.coeff n) (value i t w n • x) +
    letterSign (w.letter n) * f (edge i t w n x))

private theorem pathSum_add (c : G → X → ℚ) (k : ℕ) (x : X) (f f' : X × ι → ℚ)
    (m m' : MulAction.orbitRel.Quotient i.range X → ℚ) :
    pathSum i t w c k x (f + f') (m + m') =
      pathSum i t w c k x f m + pathSum i t w c k x f' m' := by
  simp only [pathSum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pathSum_smul (c : G → X → ℚ) (k : ℕ) (x : X) (r : ℚ) (f : X × ι → ℚ)
    (m : MulAction.orbitRel.Quotient i.range X → ℚ) :
    pathSum i t w c k x (r • f) (r • m) = r * pathSum i t w c k x f m := by
  simp only [pathSum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Every cochain `(f, m)` that vanishes along the paths of length `k` starting in `V` is trivial
off the edges in `F`: `m` vanishes at the vertices on which the coefficients do not act freely, and
`f` is on the other edges the difference of a function on the vertices. -/
private def IsRigid (c : G → X → ℚ) (k : ℕ) (V : Finset X) (F : Set (X × ι)) : Prop :=
  ∀ (f : X × ι → ℚ) (m : MulAction.orbitRel.Quotient i.range X → ℚ),
    (∀ x ∈ V, pathSum i t w c k x f m = 0) →
      (∀ x, ¬ IsFreeAt i x → m (vertex i x) = 0) ∧
        ∃ h : MulAction.orbitRel.Quotient i.range X → ℚ,
          ∀ e : X × ι, e ∉ F → f e = h (vertex i (t e.2 • e.1)) - h (vertex i e.1)

open Classical in
/-- The edges crossed by the paths of length `k` starting in `V`. -/
private noncomputable def edges (k : ℕ) (V : Finset X) : Finset (X × ι) :=
  (V ×ˢ Finset.range k).image fun p => edge i t w p.2 p.1

open Classical in
/-- The vertices met by the paths of length `k` starting in `V`. -/
private noncomputable def vertices (k : ℕ) (V : Finset X) :
    Finset (MulAction.orbitRel.Quotient i.range X) :=
  (V ×ˢ Finset.range k).image fun p => vertex i (value i t w p.2 • p.1)

open Classical in
/-- The vertices met by these paths on which the coefficients act freely. -/
private noncomputable def freeVertices (k : ℕ) (V : Finset X) :
    Finset (MulAction.orbitRel.Quotient i.range X) :=
  (vertices i t w k V).filter fun o => ∃ x, vertex i x = o ∧ IsFreeAt i x

variable {i t w} {k : ℕ} {V : Finset X}

private theorem edge_mem {x : X} (hx : x ∈ V) {n : ℕ} (hn : n < k) :
    edge i t w n x ∈ edges i t w k V := by
  classical
  exact Finset.mem_image.2 ⟨(x, n), Finset.mem_product.2 ⟨hx, Finset.mem_range.2 hn⟩, rfl⟩

private theorem mem_edges {e : X × ι} (he : e ∈ edges i t w k V) :
    ∃ x ∈ V, ∃ n < k, edge i t w n x = e := by
  classical
  obtain ⟨⟨x, n⟩, hp, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨hx, hn⟩ := Finset.mem_product.1 hp
  exact ⟨x, hx, n, Finset.mem_range.1 hn, rfl⟩

private theorem vertex_mem {x : X} (hx : x ∈ V) {n : ℕ} (hn : n < k) :
    vertex i (value i t w n • x) ∈ vertices i t w k V := by
  classical
  exact Finset.mem_image.2 ⟨(x, n), Finset.mem_product.2 ⟨hx, Finset.mem_range.2 hn⟩, rfl⟩

private theorem mem_vertices {o : MulAction.orbitRel.Quotient i.range X}
    (ho : o ∈ vertices i t w k V) : ∃ x ∈ V, ∃ n < k, vertex i (value i t w n • x) = o := by
  classical
  obtain ⟨⟨x, n⟩, hp, rfl⟩ := Finset.mem_image.1 ho
  obtain ⟨hx, hn⟩ := Finset.mem_product.1 hp
  exact ⟨x, hx, n, Finset.mem_range.1 hn, rfl⟩

/-- The ends of the edges crossed by closed paths are vertices of these paths. -/
private theorem foot_mem (hV : ∀ x ∈ V, value i t w k • x = x) {e : X × ι}
    (he : e ∈ edges i t w k V) (b : Bool) : foot i t (e, b) ∈ vertices i t w k V := by
  obtain ⟨x, hx, n, hn, rfl⟩ := mem_edges he
  by_cases h : b = (w.letter n).2
  · rw [h, ← startHalf, foot_startHalf]
    exact vertex_mem hx hn
  · rw [show b = !(w.letter n).2 by cases b <;> simp_all, ← endHalf, foot_endHalf]
    rcases Nat.lt_or_ge (n + 1) k with h1 | h1
    · exact vertex_mem hx h1
    · rw [show n + 1 = k by omega, hV x hx]
      simpa [value] using vertex_mem (i := i) (t := t) (w := w) hx (show 0 < k by omega)

/-- For rigid closed paths, the number of edges is less than the number of paths plus the number of
vertices on which the coefficients act freely. -/
private theorem card_edges_lt {c : G → X → ℚ} (hk : 0 < k) (hne : V.Nonempty)
    (hV : ∀ x ∈ V, value i t w k • x = x) {F : Set (X × ι)}
    (hF : ∀ e ∈ edges i t w k V, e ∉ F) (hR : IsRigid i t w c k V F) :
    (edges i t w k V).card < V.card + (freeVertices i t w k V).card := by
  classical
  set E := edges i t w k V
  set C := vertices i t w k V
  set C₀ := freeVertices i t w k V
  set C₁ := C \ C₀
  have hcard : C₁.card + C₀.card = C.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  -- cochains supported on the paths, extended by zero
  let xE : (E → ℚ) →ₗ[ℚ] (X × ι → ℚ) := ExtendByZero.linearMap ℚ ℚ Subtype.val
  let xC : (C₁ → ℚ) →ₗ[ℚ] (MulAction.orbitRel.Quotient i.range X → ℚ) :=
    ExtendByZero.linearMap ℚ ℚ Subtype.val
  have hxE : ∀ (a : E → ℚ) (e : E), xE a e = a e := fun a e =>
    Subtype.val_injective.extend_apply a 0 e
  have hxC : ∀ (a : C₁ → ℚ) (e : C₁), xC a e = a e := fun a e =>
    Subtype.val_injective.extend_apply a 0 e
  -- `Φ` evaluates them along the paths, and `B` takes differences of functions on the vertices
  let Φ : ((E → ℚ) × (C₁ → ℚ)) →ₗ[ℚ] (V → ℚ) :=
    { toFun := fun a x => pathSum i t w c k x.1 (xE a.1) (xC a.2)
      map_add' := fun a a' => funext fun x => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, pathSum_add, Pi.add_apply]
      map_smul' := fun r a => funext fun x => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, pathSum_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply] }
  let B : (C → ℚ) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun h e => h ⟨_, foot_mem hV e.2 false⟩ - h ⟨_, foot_mem hV e.2 true⟩
      map_add' := fun h h' => funext fun e => by simp only [Pi.add_apply]; ring
      map_smul' := fun r h => funext fun e => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : ∀ a ∈ LinearMap.ker Φ, a.2 = 0 ∧ a.1 ∈ LinearMap.range B := by
    intro a ha
    obtain ⟨hm, h, hh⟩ := hR (xE a.1) (xC a.2) fun x hx => congrFun ha ⟨x, hx⟩
    constructor
    · funext o
      obtain ⟨ho, ho'⟩ := Finset.mem_sdiff.1 o.2
      obtain ⟨x, -, n, -, hp⟩ := mem_vertices ho
      have := hm (value i t w n • x) fun hf => ho' (Finset.mem_filter.2 ⟨ho, _, hp, hf⟩)
      rwa [hp, hxC] at this
    · refine ⟨fun o => h o, funext fun e => ?_⟩
      have := hh e (hF e e.2)
      rw [hxE] at this
      exact this.symm
  have h1 : Module.finrank ℚ (LinearMap.ker Φ) ≤ Module.finrank ℚ (LinearMap.range B) := by
    let ψ : LinearMap.ker Φ →ₗ[ℚ] LinearMap.range B :=
      LinearMap.codRestrict _ ((LinearMap.fst ℚ _ _).comp (LinearMap.ker Φ).subtype)
        fun a => (hker a.1 a.2).2
    refine LinearMap.finrank_le_finrank_of_injective (f := ψ) fun a b hab => ?_
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hab)
      ((hker a.1 a.2).1.trans (hker b.1 b.2).1.symm))
  have h2 := LinearMap.finrank_range_add_finrank_ker Φ
  have h3 := LinearMap.finrank_range_add_finrank_ker B
  have h4 : Module.finrank ℚ (LinearMap.range Φ) ≤ V.card := by
    simpa using Submodule.finrank_le (LinearMap.range Φ)
  -- constant functions have no differences
  have h5 : 0 < Module.finrank ℚ (LinearMap.ker B) := by
    obtain ⟨x, hx⟩ := hne
    refine Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨fun _ => 1, LinearMap.mem_ker.2 (funext fun e => sub_self _)⟩, fun h => ?_⟩
    have := congrFun (congrArg Subtype.val h) ⟨_, vertex_mem hx hk⟩
    simp at this
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2 h3
  omega

end Rigid

/-! ### Topmost passages -/

section Order

variable {G ι P X : Type*} [Group G] [Group P] [MulAction P X]

/-- The elements above `1` in a left-invariant partial order on the cosets of the subgroup
generated by `v`. -/
private structure IsCone (v : P) (S : Set P) : Prop where
  mul_mem : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S
  one_notMem : (1 : P) ∉ S
  mul_mem_iff : ∀ a, a * v ∈ S ↔ a ∈ S
  inv_mul_mem_iff : ∀ a, v⁻¹ * a ∈ S ↔ a ∈ S

variable (i : G →* P) (t : ι → P) (w : Word G ι)

/-- The cone `S` compares any two steps of a period that cross edges of the same unknown. -/
private def Compares (k : ℕ) (S : Set P) : Prop :=
  ∀ a b, (w.letter a).1 = (w.letter b).1 → a ≡ b [MOD k] ∨
    (edgeOrigin i t w b)⁻¹ * edgeOrigin i t w a ∈ S ∨
      (edgeOrigin i t w a)⁻¹ * edgeOrigin i t w b ∈ S

/-- Among the paths starting in `V`, the one from `x` is topmost over the edge it crosses at
step `a`. -/
private def IsTop (V : Finset X) (S : Set P) (a : ℕ) (x : X) : Prop :=
  ∀ y ∈ V, ∀ b, edge i t w b y = edge i t w a x →
    (edgeOrigin i t w b)⁻¹ * edgeOrigin i t w a ∉ S

/-- Some edge is crossed exactly once by the paths of length `k` starting in `V`. -/
private def HasSimpleEdge (k : ℕ) (V : Finset X) : Prop :=
  ∃ x ∈ V, ∃ a < k, ∀ y ∈ V, ∀ b < k, edge i t w b y = edge i t w a x → y = x ∧ b = a

variable {i t w} {k : ℕ} {S : Set P} {V : Finset X}

private theorem IsCone.mem_mod (hw : w.IsCyclic k) (hS : IsCone (value i t w k) S) (a b : ℕ) :
    (edgeOrigin i t w (b % k))⁻¹ * edgeOrigin i t w (a % k) ∈ S ↔
      (edgeOrigin i t w b)⁻¹ * edgeOrigin i t w a ∈ S := by
  have h1 : Periodic (fun a => (edgeOrigin i t w (b % k))⁻¹ * edgeOrigin i t w a ∈ S) k :=
    fun a => by simp only [hw.edgeOrigin_add, ← mul_assoc, hS.mul_mem_iff]
  have h2 : Periodic (fun b => (edgeOrigin i t w b)⁻¹ * edgeOrigin i t w a ∈ S) k :=
    fun b => by simp only [hw.edgeOrigin_add, mul_inv_rev, mul_assoc, hS.inv_mul_mem_iff]
  exact iff_of_eq ((h1.map_mod_nat a).trans (h2.map_mod_nat b))

private theorem isTop_mod (hw : w.IsCyclic k) (hS : IsCone (value i t w k) S) {x : X}
    (hx : value i t w k • x = x) (a : ℕ) : IsTop i t w V S (a % k) x ↔ IsTop i t w V S a x := by
  have h : Periodic (fun a => IsTop i t w V S a x) k := fun a => by
    have h1 : edge i t w (a + k) x = edge i t w a x := by
      rw [← hw.edge_mod hx, Nat.add_mod_right, hw.edge_mod hx]
    simp only [IsTop, h1, hw.edgeOrigin_add, ← mul_assoc, hS.mul_mem_iff]
  exact iff_of_eq (h.map_mod_nat a)

/-- Two passages over the same edge, neither of which is above the other, coincide. -/
private theorem eq_of_notMem (hw : w.IsCyclic k) (hV : ∀ x ∈ V, value i t w k • x = x)
    (hc : Compares i t w k S) {x y : X} (hx : x ∈ V) (hy : y ∈ V) {a b : ℕ}
    (hab : edge i t w a x = edge i t w b y)
    (h1 : (edgeOrigin i t w b)⁻¹ * edgeOrigin i t w a ∉ S)
    (h2 : (edgeOrigin i t w a)⁻¹ * edgeOrigin i t w b ∉ S) : a ≡ b [MOD k] ∧ x = y := by
  have h : a ≡ b [MOD k] := (hc a b (congrArg Prod.snd hab)).resolve_right (not_or.2 ⟨h1, h2⟩)
  refine ⟨h, ?_⟩
  rw [← hw.edge_mod (hV x hx), ← hw.edge_mod (hV y hy), h] at hab
  exact smul_left_cancel _ (congrArg Prod.fst hab)

/-- Among finitely many elements some is maximal for the order given by a cone. -/
private theorem exists_maximal {S : Set P} (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hone : (1 : P) ∉ S) {α : Type*} [Finite α] [Nonempty α] (e : α → P) :
    ∃ a, ∀ b, (e b)⁻¹ * e a ∉ S := by
  let r : α → α → Prop := fun a b => (e a)⁻¹ * e b ∈ S
  have : IsTrans α r := ⟨fun a b c hab hbc => by
    simpa only [mul_assoc, mul_inv_cancel_left] using hmul _ hab _ hbc⟩
  have : Std.Irrefl r := ⟨fun a h => hone (by simpa [r] using h)⟩
  obtain ⟨a, -, ha⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ Set.univ_nonempty
  exact ⟨a, fun b => ha b trivial⟩

/-- Some step of the period is maximal and some step is minimal. -/
private theorem exists_extremal_steps (hw : w.IsCyclic k) (hS : IsCone (value i t w k) S) :
    (∃ a, ∀ b, (edgeOrigin i t w b)⁻¹ * edgeOrigin i t w a ∉ S) ∧
      ∃ a < k, ∀ b, (edgeOrigin i t w a)⁻¹ * edgeOrigin i t w b ∉ S := by
  have : Nonempty (Fin k) := ⟨⟨0, hw.pos⟩⟩
  constructor
  · obtain ⟨a, ha⟩ := exists_maximal hS.mul_mem hS.one_notMem fun a : Fin k => edgeOrigin i t w a
    refine ⟨a, fun b hb => ha ⟨b % k, Nat.mod_lt _ hw.pos⟩ ?_⟩
    rw [← hS.mem_mod hw, Nat.mod_eq_of_lt a.2] at hb
    exact hb
  · obtain ⟨a, ha⟩ := exists_maximal (S := {q | q⁻¹ ∈ S})
      (fun a ha b hb => by simpa using hS.mul_mem _ hb _ ha) (by simpa using hS.one_notMem)
      fun a : Fin k => edgeOrigin i t w a
    refine ⟨a, a.2, fun b hb => ha ⟨b % k, Nat.mod_lt _ hw.pos⟩ ?_⟩
    rw [← hS.mem_mod hw, Nat.mod_eq_of_lt a.2] at hb
    simpa using hb

/-- If no edge is crossed exactly once, each path stops being topmost at some step. -/
private theorem exists_isTop_not_isTop (hw : w.IsCyclic k) (hV : ∀ x ∈ V, value i t w k • x = x)
    (hS : IsCone (value i t w k) S) (hc : Compares i t w k S) (hE : ¬ HasSimpleEdge i t w k V)
    {x : X} (hx : x ∈ V) : ∃ a, IsTop i t w V S a x ∧ ¬ IsTop i t w V S (a + 1) x := by
  obtain ⟨⟨a, ha⟩, b, hbk, hb⟩ := exists_extremal_steps hw hS
  have hbot : ¬ IsTop i t w V S b x := by
    intro h
    refine hE ⟨x, hx, b, hbk, fun y hy c hck hcb => ?_⟩
    obtain ⟨h1, h2⟩ := eq_of_notMem hw hV hc hx hy hcb.symm (h y hy c hcb) (hb c)
    exact ⟨h2.symm, (Nat.ModEq.eq_of_lt_of_lt h1 hbk hck).symm⟩
  by_contra! hcon
  have hall : ∀ n, IsTop i t w V S (a + n) x := by
    intro n
    induction n with
    | zero => exact fun y _ b' _ => ha b'
    | succ n ih => exact hcon _ ih
  have h1 := hall (b + a * k - a)
  have h2 : a ≤ a * k := Nat.le_mul_of_pos_right a hw.pos
  rw [show a + (b + a * k - a) = b + a * k by omega, ← isTop_mod hw hS (hV x hx),
    Nat.add_mul_mod_self_right, isTop_mod hw hS (hV x hx)] at h1
  exact hbot h1

/-- Every vertex met by the paths, on which the coefficients act freely, is passed by a path that is
topmost on both sides. -/
private theorem exists_isTop_isTop (hw : w.IsCyclic k) (hV : ∀ x ∈ V, value i t w k • x = x)
    (hS : IsCone (value i t w k) S) {o : MulAction.orbitRel.Quotient i.range X}
    (ho : o ∈ freeVertices i t w k V) :
    ∃ x ∈ V, ∃ a, vertex i (value i t w (a + 1) • x) = o ∧ IsTop i t w V S a x ∧
      IsTop i t w V S (a + 1) x := by
  classical
  obtain ⟨ho', z, rfl, hz⟩ := Finset.mem_filter.1 ho
  obtain ⟨x₁, hx₁, a₁, ha₁, h1⟩ := mem_vertices ho'
  have hk := hw.pos
  -- the passages through the vertex, each with the coefficient carrying `z` to its point
  let T := {p : V × Fin k // vertex i (value i t w (p.2 + 1) • (p.1 : X)) = vertex i z}
  have hγ : ∀ p : T, ∃ b : G, i b • z = value i t w (p.1.2 + 1) • (p.1.1 : X) := fun p =>
    vertex_eq_iff.1 p.2
  choose γ hγ using hγ
  have hne : Nonempty T := by
    refine ⟨(⟨x₁, hx₁⟩, ⟨(a₁ + k - 1) % k, Nat.mod_lt _ hk⟩), ?_⟩
    have h2 : ((a₁ + k - 1) % k + 1) % k = a₁ % k := by
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]
    rw [← h1, ← hw.value_smul_mod (hV x₁ hx₁) ((a₁ + k - 1) % k + 1), h2,
      hw.value_smul_mod (hV x₁ hx₁)]
  obtain ⟨p, hpmax⟩ := exists_maximal hS.mul_mem hS.one_notMem
    fun p : T => (i (γ p))⁻¹ * value i t w (p.1.2 + 1)
  -- `p` is maximal among the passages at all steps
  have hmax : ∀ y ∈ V, ∀ b, ∀ e : G, i e • z = value i t w (b + 1) • y →
      ((i e)⁻¹ * value i t w (b + 1))⁻¹ * ((i (γ p))⁻¹ * value i t w (p.1.2 + 1)) ∉ S := by
    intro y hy b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro e he
      rcases Nat.lt_or_ge b k with hb | hb
      · let q : T := ⟨(⟨y, hy⟩, ⟨b, hb⟩), (vertex_eq_iff.2 ⟨e, he⟩)⟩
        have hq : γ q = e := hz.smul_inj ((hγ q).trans he.symm)
        have := hpmax q
        rw [hq] at this
        exact this
      · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
        rw [show b' + k + 1 = b' + 1 + k by ring, hw.value_add] at he ⊢
        rw [mul_smul, hV y hy] at he
        have := ih b' (by omega) e he
        simp only [mul_inv_rev, mul_assoc] at this ⊢
        rwa [hS.inv_mul_mem_iff]
  obtain ⟨⟨⟨x, hx⟩, a, hak⟩, hpc⟩ := p
  simp only at hmax hpc
  have hγp := hγ ⟨⟨⟨x, hx⟩, a, hak⟩, hpc⟩
  set e₀ := γ ⟨⟨⟨x, hx⟩, a, hak⟩, hpc⟩
  simp only at hγp
  -- maximality over an edge attached to the vertex, for both sides at once
  have key : ∀ (q : ι × Bool) (b : G), ∀ y ∈ V, ∀ n, (w.letter n).1 = q.1 →
      edgeOrigin i t w n • y = (originShift t q * i b * value i t w (a + 1)) • x →
        (edgeOrigin i t w n)⁻¹ * (originShift t q * i b * value i t w (a + 1)) ∉ S := by
    intro q b y hy n hn hedge hmem
    have hq : w.letter n = invLetter q ∨ w.letter n = q := by
      rcases h : w.letter n with ⟨u, _ | _⟩ <;> rcases q with ⟨u', _ | _⟩ <;>
        simp_all [invLetter]
    rcases hq with hq | hq
    · have h3 : edgeOrigin i t w n = originShift t q * value i t w (n + 1) := by
        rw [edgeOrigin_eq, hq, invLetter_invLetter]
      rw [h3] at hedge hmem
      rw [mul_assoc, mul_smul, mul_smul, smul_left_cancel_iff, mul_smul, ← hγp, smul_smul,
        ← map_mul] at hedge
      refine hmax y hy n (b * e₀) hedge.symm ?_
      convert hmem using 1
      rw [map_mul]
      group
    · -- pass to a later step, so that there is a previous one
      obtain ⟨m, hm⟩ : ∃ m, n + k = m + 1 := ⟨n + k - 1, by omega⟩
      have h3 : edgeOrigin i t w n * value i t w k =
          originShift t q * i (w.coeff (n + k)) * value i t w (m + 1) := by
        rw [← hw.edgeOrigin_add, edgeOrigin, hw.letter_add, hq, hm]
      rw [← hS.inv_mul_mem_iff, ← mul_assoc, ← mul_inv_rev, h3] at hmem
      rw [← hV y hy, ← mul_smul, h3] at hedge
      simp only [mul_smul] at hedge
      rw [smul_left_cancel_iff, ← hγp, smul_smul (i b), ← map_mul] at hedge
      refine hmax y hy m ((w.coeff (n + k))⁻¹ * (b * e₀)) ?_ ?_
      · rw [map_mul, mul_smul, ← hedge, map_inv, inv_smul_smul]
      · convert hmem using 1
        rw [map_mul, map_mul, map_inv]
        group
  refine ⟨x, hx, a, hpc, fun y hy n hn => ?_, fun y hy n hn => ?_⟩
  · have h1 : edgeOrigin i t w a =
        originShift t (invLetter (w.letter a)) * i 1 * value i t w (a + 1) := by
      rw [edgeOrigin_eq, map_one, mul_one]
    rw [h1]
    refine key _ _ y hy n (congrArg Prod.snd hn) ?_
    rw [← h1]
    exact congrArg Prod.fst hn
  · exact key (w.letter (a + 1)) (w.coeff (a + 1)) y hy n (congrArg Prod.snd hn)
      (congrArg Prod.fst hn)

/-- If no edge is crossed exactly once, the number of edges of the closed paths starting in `V` is
at least the number of paths plus the number of vertices on which the coefficients act freely. -/
private theorem card_le_card_edges (hw : w.IsCyclic k) (hV : ∀ x ∈ V, value i t w k • x = x)
    (hS : IsCone (value i t w k) S) (hc : Compares i t w k S) (hE : ¬ HasSimpleEdge i t w k V) :
    V.card + (freeVertices i t w k V).card ≤ (edges i t w k V).card := by
  classical
  choose a ha ha' using fun x : V => exists_isTop_not_isTop hw hV hS hc hE x.2
  have h2 : ∀ o : freeVertices i t w k V, ∃ y : V, ∃ b,
      vertex i (value i t w (b + 1) • y.1) = o ∧ IsTop i t w V S b y.1 ∧
        IsTop i t w V S (b + 1) y.1 := fun o => by
    obtain ⟨y, hy, b, h⟩ := exists_isTop_isTop (V := V) hw hV hS o.2
    exact ⟨⟨y, hy⟩, b, h⟩
  choose y b hb hb1 hb2 using h2
  -- a topmost passage is determined by its edge
  have huniq : ∀ (x x' : V) (m m' : ℕ), IsTop i t w V S m x.1 → IsTop i t w V S m' x'.1 →
      edge i t w m x.1 = edge i t w m' x'.1 → m ≡ m' [MOD k] ∧ x = x' := by
    intro x x' m m' hm hm' h
    obtain ⟨h3, h4⟩ := eq_of_notMem hw hV hc x.2 x'.2 h (hm _ x'.2 _ h.symm) (hm' _ x.2 _ h)
    exact ⟨h3, Subtype.ext h4⟩
  have hmod : ∀ (x : V) (m m' : ℕ), m ≡ m' [MOD k] →
      (IsTop i t w V S (m + 1) x.1 ↔ IsTop i t w V S (m' + 1) x.1) := fun x m m' h => by
    rw [← isTop_mod hw hS (hV x x.2), show (m + 1) % k = (m' + 1) % k from h.add_right 1,
      isTop_mod hw hS (hV x x.2)]
  have hmem : ∀ (x : V) (m : ℕ), edge i t w m x.1 ∈ edges i t w k V := fun x m => by
    rw [← hw.edge_mod (hV x x.2)]
    exact edge_mem x.2 (Nat.mod_lt _ hw.pos)
  let φ : V ⊕ freeVertices i t w k V → edges i t w k V :=
    Sum.elim (fun x => ⟨_, hmem x (a x)⟩) fun o => ⟨_, hmem (y o) (b o)⟩
  have hφ : Injective φ := by
    rintro (x | o) (x' | o') h <;> have h := congrArg Subtype.val h
    · exact congrArg _ (huniq _ _ _ _ (ha x) (ha x') h).2
    · obtain ⟨h3, h4⟩ := huniq _ _ _ _ (ha x) (hb1 o') h
      exact absurd ((hmod x _ _ h3).2 (h4 ▸ hb2 o')) (ha' x)
    · obtain ⟨h3, h4⟩ := huniq _ _ _ _ (ha x') (hb1 o) h.symm
      exact absurd ((hmod x' _ _ h3).2 (h4 ▸ hb2 o)) (ha' x')
    · obtain ⟨h3, h4⟩ := huniq _ _ _ _ (hb1 o) (hb1 o') h
      refine congrArg _ (Subtype.ext ?_)
      rw [← hb o, ← hb o', h4, ← hw.value_smul_mod (hV _ (y o').2),
        show (b o + 1) % k = (b o' + 1) % k from h3.add_right 1,
        hw.value_smul_mod (hV _ (y o').2)]
  simpa using Fintype.card_le_of_injective φ hφ

/-- Rigidity is kept when a path is removed together with an edge that only it crosses, once. -/
private theorem IsRigid.erase [DecidableEq X] {c : G → X → ℚ} {F : Set (X × ι)}
    (hR : IsRigid i t w c k V F) {x₁ : X} (hx₁ : x₁ ∈ V) {a₁ : ℕ} (ha₁ : a₁ < k)
    (h : ∀ y ∈ V, ∀ b < k, edge i t w b y = edge i t w a₁ x₁ → y = x₁ ∧ b = a₁) :
    IsRigid i t w c k (V.erase x₁) (insert (edge i t w a₁ x₁) F) := by
  classical
  intro f m hf
  set e₀ := edge i t w a₁ x₁ with he₀
  -- correct `f` at the removed edge
  let δ : X × ι → ℚ := Pi.single e₀ 1
  have h1 : ∀ x ∈ V, x ≠ x₁ → pathSum i t w c k x δ 0 = 0 := by
    intro x hx hne
    refine Finset.sum_eq_zero fun j hj => ?_
    have : edge i t w j x ≠ e₀ := fun h2 => hne (h x hx j (Finset.mem_range.1 hj) h2).1
    simp [δ, this]
  have h2 : pathSum i t w c k x₁ δ 0 = letterSign (w.letter a₁) := by
    rw [pathSum, Finset.sum_eq_single a₁]
    · simp [δ, he₀]
    · intro j hj hne
      have : edge i t w j x₁ ≠ e₀ := fun h2 => hne (h x₁ hx₁ j (Finset.mem_range.1 hj) h2).2
      simp [δ, this]
    · exact fun h3 => absurd (Finset.mem_range.2 ha₁) h3
  have hs : letterSign (w.letter a₁) * letterSign (w.letter a₁) = 1 := by
    rcases w.letter a₁ with ⟨_, _ | _⟩ <;> simp [letterSign]
  set r : ℚ := -letterSign (w.letter a₁) * pathSum i t w c k x₁ f m with hr
  obtain ⟨hm, h', hh⟩ := hR (f + r • δ) (m + r • 0) fun x hx => by
    rw [pathSum_add, pathSum_smul]
    rcases eq_or_ne x x₁ with rfl | hne
    · rw [h2, hr]
      linear_combination (-pathSum i t w c k x f m) * hs
    · rw [h1 x hx hne, hf x (Finset.mem_erase.2 ⟨hne, hx⟩), mul_zero, add_zero]
  refine ⟨fun x hx => by simpa using hm x hx, h', fun e he => ?_⟩
  rw [Set.mem_insert_iff, not_or] at he
  rw [← hh e he.2]
  simp [δ, he.1]

/-- If the closed paths starting in `V` are rigid, the coefficients act freely. -/
private theorem isFreeAt_of_isRigid {c : G → X → ℚ} (hw : w.IsCyclic k)
    (hS : IsCone (value i t w k) S) (hc : Compares i t w k S) (V : Finset X)
    (hV : ∀ x ∈ V, value i t w k • x = x) (F : Set (X × ι))
    (hF : ∀ e ∈ edges i t w k V, e ∉ F) (hR : IsRigid i t w c k V F) (x : X) : IsFreeAt i x := by
  classical
  induction hn : V.card using Nat.strong_induction_on generalizing V F with
  | _ n ih =>
    rcases V.eq_empty_or_nonempty with rfl | hne
    · by_contra hx
      simpa using (hR 0 1 fun y hy => absurd hy (Finset.notMem_empty y)).1 x hx
    by_cases hE : HasSimpleEdge i t w k V
    · obtain ⟨x₁, hx₁, a₁, ha₁, h⟩ := hE
      refine ih _ (hn ▸ Finset.card_erase_lt_of_mem hx₁) (V.erase x₁)
        (fun y hy => hV y (Finset.mem_of_mem_erase hy)) (insert (edge i t w a₁ x₁) F)
        (fun e he => ?_) (hR.erase hx₁ ha₁ h) rfl
      obtain ⟨y, hy, b, hb, rfl⟩ := mem_edges he
      have hy' := Finset.mem_of_mem_erase hy
      rw [Set.mem_insert_iff, not_or]
      exact ⟨fun h2 => (Finset.mem_erase.1 hy).1 (h y hy' b hb h2).1, hF _ (edge_mem hy' hb)⟩
    · have h1 := card_edges_lt hw.pos hne hV hF hR
      have h2 := card_le_card_edges hw hV hS hc hE
      omega

end Order

/-! ### A single rigid closed path -/

section OnePath

variable {G ι P X : Type*} [Group G] [Group P] [MulAction P X]
variable {i : G →* P} {t : ι → P} {w : Word G ι} {k : ℕ} {c : G → X → ℚ}

/-- A step that crosses the same edge in the same direction has the same ends. -/
private theorem ends_eq_of_edge_eq {x : X} {a b : ℕ} (h : edge i t w a x = edge i t w b x)
    (hl : w.letter a = w.letter b) :
    i (w.coeff a) • value i t w a • x = i (w.coeff b) • value i t w b • x ∧
      value i t w (a + 1) • x = value i t w (b + 1) • x := by
  have h1 := congrArg Prod.fst h
  constructor
  · simp only [edge, edgeOrigin, hl, mul_assoc, mul_smul] at h1
    exact smul_left_cancel _ h1
  · simp only [edge, edgeOrigin_eq, hl, mul_smul] at h1
    exact smul_left_cancel _ h1

/-- A reduced path does not go back where the coefficients act freely. -/
private theorem startHalf_ne_endHalf (hw : w.IsCyclic k) {x : X} {n : ℕ}
    (hfree : IsFreeAt i (value i t w (n + 1) • x)) :
    startHalf i t w x (n + 1) ≠ endHalf i t w x n := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 : w.letter (n + 1) = invLetter (w.letter n) := Prod.ext (congrArg Prod.snd h1)
    (by simpa [startHalf, endHalf, invLetter] using congrArg Prod.snd h)
  refine hw.reduced n (hfree _ ?_) h2
  have h3 := congrArg Prod.fst h1
  simp only [startHalf, endHalf, edge] at h3
  rw [edgeOrigin_eq i t w n, edgeOrigin, h2, mul_assoc, mul_smul, mul_smul, mul_smul] at h3
  exact smul_left_cancel _ h3

/-- At the vertices of a rigid closed path the coefficients act freely, and the path passes each
vertex through the same two half-edges every time. -/
private theorem isFreeAt_and_halves_eq (hw : w.IsCyclic k) {x : X} (hx : value i t w k • x = x)
    (hR : IsRigid i t w c k {x} ∅) :
    (∀ n, IsFreeAt i (value i t w n • x)) ∧
    ∀ a b, vertex i (value i t w (a + 1) • x) = vertex i (value i t w (b + 1) • x) →
      (endHalf i t w x a = endHalf i t w x b ∧
        startHalf i t w x (a + 1) = startHalf i t w x (b + 1)) ∨
      (endHalf i t w x a = startHalf i t w x (b + 1) ∧
        startHalf i t w x (a + 1) = endHalf i t w x b) := by
  classical
  have hk := hw.pos
  have hcard := card_edges_lt hk (Finset.singleton_nonempty x) (by simpa using hx) (by simp) hR
  rw [Finset.card_singleton] at hcard
  set E := edges i t w k {x}
  set C := freeVertices i t w k {x}
  have hmem : ∀ n, edge i t w n x ∈ E := fun n => by
    rw [← hw.edge_mod hx]
    exact edge_mem (Finset.mem_singleton_self x) (Nat.mod_lt _ hk)
  have hC : ∀ o : C, ∃ n, vertex i (value i t w (n + 1) • x) = o ∧
      IsFreeAt i (value i t w (n + 1) • x) := by
    rintro ⟨o, ho⟩
    obtain ⟨h1, z, rfl, hz⟩ := Finset.mem_filter.1 ho
    obtain ⟨y, hy, n, -, h2⟩ := mem_vertices h1
    obtain rfl := Finset.mem_singleton.1 hy
    have h3 : value i t w (n + k - 1 + 1) • y = value i t w n • y := by
      rw [show n + k - 1 + 1 = n + k by omega, hw.value_add, mul_smul, hx]
    exact ⟨n + k - 1, by rw [h3, h2], h3 ▸ hz.of_vertex_eq h2⟩
  choose n hn hnf using hC
  -- the two half-edges at each vertex are all the half-edges of the path
  let ψ : C × Bool → E × Bool := fun p =>
    bif p.2 then (⟨_, hmem (n p.1 + 1)⟩, (w.letter (n p.1 + 1)).2)
      else (⟨_, hmem (n p.1)⟩, !(w.letter (n p.1)).2)
  let π : E × Bool → (X × ι) × Bool := fun p => (p.1.1, p.2)
  have hψt : ∀ o, π (ψ (o, true)) = startHalf i t w x (n o + 1) := fun o => rfl
  have hψf : ∀ o, π (ψ (o, false)) = endHalf i t w x (n o) := fun o => rfl
  have hfoot : ∀ p, foot i t (π (ψ p)) = p.1 := by
    rintro ⟨o, _ | _⟩
    · rw [hψf, foot_endHalf, hn]
    · rw [hψt, foot_startHalf, hn]
  have hψ : Injective ψ := by
    rintro ⟨o, b⟩ ⟨o', b'⟩ h
    obtain rfl : o = o' := Subtype.ext (by rw [← hfoot (o, b), ← hfoot (o', b'), h])
    have h2 := startHalf_ne_endHalf hw (hnf o)
    rcases b with _ | _ <;> rcases b' with _ | _
    · rfl
    · exact absurd (by rw [← hψt, ← hψf, h]) h2
    · exact absurd (by rw [← hψt, ← hψf, h]) h2
    · rfl
  have hbij : Bijective ψ := by
    refine (Fintype.bijective_iff_injective_and_card ψ).2
      ⟨hψ, le_antisymm (Fintype.card_le_of_injective ψ hψ) ?_⟩
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    omega
  have hsurj : ∀ (m : ℕ) (b : Bool), ∃ p, π (ψ p) = (edge i t w m x, b) := fun m b => by
    obtain ⟨p, hp⟩ := hbij.2 (⟨_, hmem m⟩, b)
    exact ⟨p, by rw [hp]⟩
  have hfree : ∀ m, IsFreeAt i (value i t w m • x) := by
    intro m
    obtain ⟨p, hp⟩ := hsurj m (w.letter m).2
    have h1 := hfoot p
    rw [hp] at h1
    exact (hnf p.1).of_vertex_eq ((foot_startHalf x m).symm.trans (h1.trans (hn p.1).symm))
  refine ⟨hfree, fun a b hab => ?_⟩
  obtain ⟨⟨o, u⟩, hp : _ = endHalf i t w x a⟩ := hsurj a (!(w.letter a).2)
  obtain ⟨⟨o', u'⟩, hp' : _ = startHalf i t w x (a + 1)⟩ := hsurj (a + 1) (w.letter (a + 1)).2
  obtain ⟨⟨q, s⟩, hq : _ = endHalf i t w x b⟩ := hsurj b (!(w.letter b).2)
  obtain ⟨⟨q', s'⟩, hq' : _ = startHalf i t w x (b + 1)⟩ := hsurj (b + 1) (w.letter (b + 1)).2
  have e1 := hfoot (o, u)
  have e2 := hfoot (o', u')
  have e3 := hfoot (q, s)
  have e4 := hfoot (q', s')
  rw [hp, foot_endHalf] at e1
  rw [hp', foot_startHalf] at e2
  rw [hq, foot_endHalf] at e3
  rw [hq', foot_startHalf] at e4
  obtain rfl : o = o' := Subtype.ext (e1.symm.trans e2)
  obtain rfl : q = q' := Subtype.ext (e3.symm.trans e4)
  obtain rfl : o = q := Subtype.ext (e1.symm.trans (hab.trans e3))
  have ne1 := startHalf_ne_endHalf hw (hfree (a + 1))
  have ne2 := startHalf_ne_endHalf hw (hfree (b + 1))
  rw [← hp, ← hp'] at ne1
  rw [← hq, ← hq'] at ne2
  rw [← hp, ← hp', ← hq, ← hq']
  rcases u with _ | _ <;> rcases u' with _ | _ <;> rcases s with _ | _ <;>
    rcases s' with _ | _ <;> simp_all

/-- A rigid closed path crosses different edges at the different steps of its period. -/
private theorem modEq_of_edge_eq (hw : w.IsCyclic k) {x : X} (hx : value i t w k • x = x)
    (hR : IsRigid i t w c k {x} ∅) {a b : ℕ} (hab : edge i t w a x = edge i t w b x) :
    a ≡ b [MOD k] := by
  obtain ⟨hfree, hpair⟩ := isFreeAt_and_halves_eq hw hx hR
  have hk := hw.pos
  -- no edge is crossed in both directions
  have hopp : ∀ m b, startHalf i t w x (b + m) ≠ endHalf i t w x b := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro b h
      rcases m with _ | _ | m
      · simpa [startHalf, endHalf] using congrArg Prod.snd h
      · exact startHalf_ne_endHalf hw (hfree (b + 1)) h
      · have h1 : vertex i (value i t w (b + (m + 1) + 1) • x) =
            vertex i (value i t w (b + 1) • x) := by
          rw [← foot_endHalf x b, ← h, foot_startHalf]
          rfl
        rcases hpair _ _ h1 with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact startHalf_ne_endHalf hw (hfree (b + (m + 1) + 1)) (h.trans h2.symm)
        · refine ih m (by omega) (b + 1) ?_
          have h4 := congrArg Prod.fst h2
          have h5 := congrArg Prod.snd h2
          simp only [startHalf, endHalf] at h4 h5 ⊢
          rw [show b + 1 + m = b + (m + 1) by ring, h4]
          exact Prod.ext rfl (by simp [← h5])
  have hsame : ∀ a b, edge i t w a x = edge i t w b x → w.letter a = w.letter b := by
    intro a b hab
    by_contra hne
    have h1 : (w.letter a).1 = (w.letter b).1 := congrArg Prod.snd hab
    have h2 : (w.letter a).2 = !(w.letter b).2 := by
      have : (w.letter a).2 ≠ (w.letter b).2 := fun h => hne (Prod.ext h1 h)
      cases h3 : (w.letter a).2 <;> cases h4 : (w.letter b).2 <;> simp_all
    have h4 : w.letter (a + b * k) = w.letter a := by
      simpa using (show Periodic w.letter k from hw.letter_add).nat_mul b a
    have h5 : b ≤ b * k := Nat.le_mul_of_pos_right b hk
    refine hopp (a + b * k - b) b ?_
    rw [show b + (a + b * k - b) = a + b * k by omega]
    refine Prod.ext ?_ (by simp [startHalf, endHalf, h4, h2])
    change edge i t w (a + b * k) x = edge i t w b x
    rw [← hw.edge_mod hx, Nat.add_mul_mod_self_right, hw.edge_mod hx, hab]
  have hstep : ∀ a b, edge i t w a x = edge i t w b x →
      edge i t w (a + 1) x = edge i t w (b + 1) x ∧ w.coeff (a + 1) = w.coeff (b + 1) := by
    intro a b hab
    have h1 := hsame a b hab
    have h2 := (ends_eq_of_edge_eq hab h1).2
    have h3 : edge i t w (a + 1) x = edge i t w (b + 1) x := by
      rcases hpair a b (by rw [h2]) with ⟨-, h4⟩ | ⟨h4, -⟩
      · exact congrArg Prod.fst h4
      · have h5 : endHalf i t w x a = endHalf i t w x b := Prod.ext hab (by simp [endHalf, h1])
        exact absurd (h4.symm.trans h5) (startHalf_ne_endHalf hw (hfree (b + 1)))
    have h4 := (ends_eq_of_edge_eq h3 (hsame _ _ h3)).1
    rw [h2] at h4
    exact ⟨h3, (hfree (b + 1)).smul_inj h4⟩
  have hall : ∀ n a b, edge i t w a x = edge i t w b x →
      edge i t w (a + n) x = edge i t w (b + n) x := by
    intro n
    induction n with
    | zero => exact fun a b h => h
    | succ n ih => exact fun a b h => (hstep _ _ (ih a b h)).1
  -- a repeated edge gives a period of the word
  wlog hle : a ≤ b generalizing a b
  · exact (this hab.symm (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rfl
  have hperiod : ∀ n, w.coeff (n + d) = w.coeff n ∧ w.letter (n + d) = w.letter n := by
    intro n
    have h1 : a + 1 ≤ (a + 1) * k := Nat.le_mul_of_pos_right _ hk
    obtain ⟨m, hm⟩ : ∃ m, n + (a + 1) * k = a + m + 1 := ⟨n + (a + 1) * k - a - 1, by omega⟩
    have h3 := hstep _ _ (hall m _ _ hab)
    have h4 := hsame _ _ h3.1
    have hc : ∀ n, w.coeff (n + (a + 1) * k) = w.coeff n := fun n => by
      simpa using (show Periodic w.coeff k from hw.coeff_add).nat_mul (a + 1) n
    have hl : ∀ n, w.letter (n + (a + 1) * k) = w.letter n := fun n => by
      simpa using (show Periodic w.letter k from hw.letter_add).nat_mul (a + 1) n
    rw [show a + d + m + 1 = n + d + (a + 1) * k by omega, ← hm] at h3 h4
    exact ⟨by rw [← hc n, ← hc (n + d)]; exact h3.2.symm, by rw [← hl n, ← hl (n + d), h4]⟩
  obtain ⟨e, rfl⟩ := hw.dvd d hd (fun n => (hperiod n).1) fun n => (hperiod n).2
  exact (Nat.add_mul_mod_self_left a k e).symm

end OnePath

/-! ### Cocycles on the free product -/

section Cocycle

open Monoid.Coprod

/-- The inclusion of the coefficient group in the free product. -/
private abbrev coeffHom (G ι : Type*) [Group G] : G →* Monoid.Coprod G (FreeGroup ι) := inl

/-- The unknowns in the free product. -/
private abbrev unknown (G : Type*) {ι : Type*} [Group G] (j : ι) :
    Monoid.Coprod G (FreeGroup ι) := inr (FreeGroup.of j)

variable {G ι P X A : Type*} [Group G] [Group P] [Group A] [MulAction P X]

/-- The free product of the coefficient group with the free group on the unknowns. -/
local notation "R" => Monoid.Coprod G (FreeGroup ι)

/-- The embedding of the coefficient group. -/
local notation "γ" => coeffHom G ι

/-- The unknowns. -/
local notation "τ" => unknown G

/-- The action of `p` on `X × A` given by the values of a cocycle at `p`. -/
private def twistedSMul (p : P) (f : X → A) : Equiv.Perm (X × A) where
  toFun y := (p • y.1, f y.1 * y.2)
  invFun y := (p⁻¹ • y.1, (f (p⁻¹ • y.1))⁻¹ * y.2)
  left_inv y := by simp
  right_inv y := by simp

/-- A cocycle on the coefficient group and arbitrary values at the unknowns extend to a cocycle on
the free product. -/
private theorem exists_cocycle_extension [MulAction R X] (c : G → X → A)
    (hc : ∀ a b x, c (a * b) x = c a (γ b • x) * c b x) (f : X × ι → A) :
    ∃ C : R → X → A, (∀ p q x, C (p * q) x = C p (q • x) * C q x) ∧
      (∀ a x, C (γ a) x = c a x) ∧ ∀ j x, C (τ j) x = f (x, j) := by
  let θ₁ : G →* Equiv.Perm (X × A) :=
    { toFun := fun a => twistedSMul (γ a) (c a)
      map_one' := by
        have h : ∀ x, c 1 x = 1 := fun x => by
          have := hc 1 1 x
          rw [map_one, one_smul, one_mul] at this
          exact left_eq_mul.1 this
        ext y <;> simp [twistedSMul, h]
      map_mul' := fun a b => by
        ext y <;> simp [twistedSMul, hc, mul_smul, mul_assoc] }
  let θ₂ : FreeGroup ι →* Equiv.Perm (X × A) :=
    FreeGroup.lift fun j => twistedSMul (τ j) fun x => f (x, j)
  let θ : R →* Equiv.Perm (X × A) := lift θ₁ θ₂
  have key : ∀ p, ∃ C : X → A, ∀ y, θ p y = (p • y.1, C y.1 * y.2) := by
    intro p
    induction p using Monoid.Coprod.induction_on with
    | inl a => exact ⟨c a, fun y => by simp [θ, θ₁, twistedSMul]⟩
    | inr u =>
      induction u using FreeGroup.induction_on with
      | one => exact ⟨fun _ => 1, fun y => by simp⟩
      | of j => exact ⟨fun x => f (x, j), fun y => by simp [θ, θ₂, twistedSMul]⟩
      | inv_of j _ =>
        refine ⟨fun x => (f ((τ j)⁻¹ • x, j))⁻¹, fun y => ?_⟩
        simp only [θ, θ₂, map_inv, lift_apply_inr, FreeGroup.lift_apply_of]
        rfl
      | mul u u' hu hu' =>
        obtain ⟨C, hC⟩ := hu
        obtain ⟨C', hC'⟩ := hu'
        exact ⟨fun x => C ((inr u' : R) • x) * C' x, fun y => by
          rw [map_mul, map_mul, Equiv.Perm.mul_apply, hC', hC]
          simp [mul_smul, mul_assoc]⟩
    | mul p q hp hq =>
      obtain ⟨C, hC⟩ := hp
      obtain ⟨C', hC'⟩ := hq
      exact ⟨fun x => C (q • x) * C' x, fun y => by
        rw [map_mul, Equiv.Perm.mul_apply, hC', hC]
        simp [mul_smul, mul_assoc]⟩
  choose C hC using key
  have hval : ∀ p x, C p x = (θ p (x, 1)).2 := fun p x => by rw [hC]; simp
  refine ⟨C, fun p q x => ?_, fun a x => ?_, fun j x => ?_⟩
  · rw [hval, map_mul, Equiv.Perm.mul_apply, hC q, hC p]
    simp
  · rw [hval]
    simp [θ, θ₁, twistedSMul]
  · rw [hval]
    simp [θ, θ₂, twistedSMul]

/-- The stabiliser of a point in the coefficient group. -/
private def coeffStabilizer (i : G →* P) (x : X) : Subgroup G := (MulAction.stabilizer P x).comap i

/-- Homomorphisms on the stabilisers of representatives of the orbits are the restrictions, up to
conjugation, of a cocycle on the coefficient group. -/
private theorem exists_cocycle (i : G →* P)
    (φ : ∀ o : MulAction.orbitRel.Quotient i.range X, coeffStabilizer i o.out →* A) :
    ∃ c : G → X → A, (∀ a b x, c (a * b) x = c a (i b • x) * c b x) ∧
      (∀ x, IsFreeAt i x → ∀ a, c a x = 1) ∧
      ∀ x, ∃ s : G, ∀ b : coeffStabilizer i (vertex i x).out,
        i (s * b * s⁻¹) • x = x ∧ c (s * b * s⁻¹) x = φ _ b := by
  classical
  have hs : ∀ x : X, ∃ s : G, i s • (vertex i x).out = x := fun x =>
    vertex_eq_iff.1 (vertex_out (vertex i x)).symm
  choose s hs using hs
  have hmem : ∀ (a : G) (x : X),
      (s (i a • x))⁻¹ * a * s x ∈ coeffStabilizer i (vertex i x).out := by
    intro a x
    change i _ • _ = _
    rw [map_mul, map_mul, mul_smul, mul_smul, hs, map_inv, inv_smul_eq_iff]
    have := hs (i a • x)
    rw [vertex_smul] at this
    exact this.symm
  -- extend the homomorphisms to functions on `G`, so that the orbit can vary
  let φ' : MulAction.orbitRel.Quotient i.range X → G → A := fun o a =>
    if h : a ∈ coeffStabilizer i o.out then φ o ⟨a, h⟩ else 1
  have hφ' : ∀ o a b, a ∈ coeffStabilizer i o.out → b ∈ coeffStabilizer i o.out →
      φ' o (a * b) = φ' o a * φ' o b := by
    intro o a b ha hb
    simp only [φ', dite_eq_left ha, dite_eq_left hb, dite_eq_left (mul_mem ha hb), ← map_mul]
    rfl
  refine ⟨fun a x => φ' (vertex i x) ((s (i a • x))⁻¹ * a * s x), fun a b x => ?_,
    fun x hx a => ?_, fun x => ⟨s x, fun b => ?_⟩⟩
  · have h1 := hmem a (i b • x)
    simp only
    rw [vertex_smul] at h1 ⊢
    rw [← hφ' _ _ _ h1 (hmem b x), map_mul, mul_smul]
    congr 1
    group
  · have h2 : (s (i a • x))⁻¹ * a * s x = 1 :=
      (hx.of_vertex_eq (vertex_out (vertex i x))) _ (hmem a x)
    simp only [h2, φ', dite_eq_left (one_mem (coeffStabilizer i (vertex i x).out))]
    exact map_one _
  · have h1 : i (s x * b * (s x)⁻¹) • x = x := by
      have h2 : i (b : G) • (vertex i x).out = (vertex i x).out := b.2
      have h3 : (i (s x))⁻¹ • x = (vertex i x).out := by rw [inv_smul_eq_iff, hs]
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, h3, h2, hs]
    refine ⟨h1, ?_⟩
    simp only [h1]
    rw [show (s x)⁻¹ * (s x * b * (s x)⁻¹) * s x = b by group]
    simp only [φ', dite_eq_left b.2]

end Cocycle

/-! ### Locally indicable groups -/

section LocallyIndicable

open Monoid.Coprod

variable {G ι X : Type*} [Group G]

/-- The free product of the coefficient group with the free group on the unknowns. -/
local notation "R" => Monoid.Coprod G (FreeGroup ι)

/-- The embedding of the coefficient group. -/
local notation "γ" => coeffHom G ι

/-- The unknowns. -/
local notation "τ" => unknown G

/-- Every nontrivial finitely generated subgroup has a nontrivial homomorphism to `ℚ`. -/
private def IsLocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, IsMulFG H → H ≠ ⊥ → ∃ φ : H →* Multiplicative ℚ, φ ≠ 1

section Action

variable [MulAction (Monoid.Coprod G (FreeGroup ι)) X]

/-- The stabiliser of a point in the coefficient group is finitely generated when its stabiliser
in the free product is. -/
private theorem isMulFG_coeffStabilizer (o : MulAction.orbitRel.Quotient (γ).range X)
    (h : IsMulFG (MulAction.stabilizer R o.out)) : IsMulFG (coeffStabilizer γ o.out) := by
  classical
  have ho : vertex γ o.out = o := vertex_out o
  -- it is a retract
  let φ : ∀ o' : MulAction.orbitRel.Quotient (γ).range X,
      coeffStabilizer γ o'.out →* coeffStabilizer γ o.out := fun o' =>
    if h : o' = o then (MulEquiv.subgroupCongr (by rw [h])).toMonoidHom else 1
  obtain ⟨c, hc, -, hc'⟩ := exists_cocycle γ φ
  obtain ⟨C, hC, hCc, -⟩ := exists_cocycle_extension c hc fun _ => 1
  obtain ⟨s, hs⟩ := hc' o.out
  have hφ : φ (vertex γ o.out) = (MulEquiv.subgroupCongr (by rw [ho])).toMonoidHom := by
    simp only [φ, ho, dite_true]
  let r : MulAction.stabilizer R o.out →* coeffStabilizer γ o.out :=
    MonoidHom.mk' (fun q => C q o.out) fun p q => by
      rw [Subgroup.coe_mul, hC, show (q : R) • o.out = o.out from q.2]
  refine IsMulFG.of_surjective r fun b => ?_
  obtain ⟨h1, h2⟩ := hs ⟨b, by rw [ho]; exact b.2⟩
  refine ⟨⟨_, h1⟩, ?_⟩
  change C _ _ = _
  rw [hCc, h2, hφ]
  rfl

/-- For a locally indicable group of coefficients and finitely generated stabilisers, some cocycle
with values in `ℚ` is nontrivial on every nontrivial stabiliser. -/
private theorem exists_detecting_cocycle (hG : IsLocallyIndicable G)
    (h : ∀ x : X, IsMulFG (MulAction.stabilizer R x)) :
    ∃ c : G → X → Multiplicative ℚ, (∀ a b x, c (a * b) x = c a (γ b • x) * c b x) ∧
      (∀ x, IsFreeAt γ x → ∀ a, c a x = 1) ∧
        ∀ x, ¬ IsFreeAt γ x → ∃ a, γ a • x = x ∧ c a x ≠ 1 := by
  have h1 : ∀ o : MulAction.orbitRel.Quotient (γ).range X,
      ∃ φ : coeffStabilizer γ o.out →* Multiplicative ℚ, coeffStabilizer γ o.out ≠ ⊥ → φ ≠ 1 := by
    intro o
    by_cases h2 : coeffStabilizer γ o.out = ⊥
    · exact ⟨1, fun h3 => absurd h2 h3⟩
    · obtain ⟨φ, hφ⟩ := hG _ (isMulFG_coeffStabilizer o (h _)) h2
      exact ⟨φ, fun _ => hφ⟩
  choose φ hφ using h1
  obtain ⟨c, hc, hc1, hc2⟩ := exists_cocycle γ φ
  refine ⟨c, hc, hc1, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := hc2 x
  have h2 : coeffStabilizer γ (vertex γ x).out ≠ ⊥ := by
    refine fun h3 => hx (IsFreeAt.of_vertex_eq (vertex_out _).symm fun a ha => ?_)
    have h5 : a ∈ coeffStabilizer γ (vertex γ x).out := ha
    rw [h3] at h5
    exact Subgroup.mem_bot.1 h5
  obtain ⟨b, hb⟩ : ∃ b, φ _ b ≠ 1 := by
    by_contra! h3
    exact hφ _ h2 (MonoidHom.ext h3)
  exact ⟨_, (hs b).1, (hs b).2 ▸ hb⟩

variable {w : Word G ι} {k : ℕ}

/-- Suppose `R` acts transitively on `X` with base point `x₀` and the paths of length `k` reading
`w` from `V` are closed. Let `c` be a `ℚ`-valued cocycle for the action of `G` via `γ` such that
`c a x = 1` for all `a` at each free point `x` and `c` is nontrivial on every nontrivial
`G`-stabiliser. If every homomorphism from the `R`-stabiliser of `x₀` to `ℚ` that vanishes on all
`u⁻¹ * value γ τ w k * u` with `u • x₀ ∈ V` is trivial, these paths are rigid relative to `c`. -/
private theorem isRigid_of_hom_eq_one {x₀ : X} (htrans : ∀ x : X, ∃ p : R, p • x₀ = x)
    {V : Finset X} (hV : ∀ x ∈ V, value γ τ w k • x = x)
    (hφ : ∀ φ : MulAction.stabilizer R x₀ →* Multiplicative ℚ,
      (∀ u : R, u • x₀ ∈ V →
        ∀ h : u⁻¹ * value γ τ w k * u ∈ MulAction.stabilizer R x₀, φ ⟨_, h⟩ = 1) → φ = 1)
    {c : G → X → Multiplicative ℚ} (hc : ∀ a b x, c (a * b) x = c a (γ b • x) * c b x)
    (hc1 : ∀ x, IsFreeAt γ x → ∀ a, c a x = 1)
    (hc2 : ∀ x, ¬ IsFreeAt γ x → ∃ a, γ a • x = x ∧ c a x ≠ 1) :
    IsRigid γ τ w (fun a x => (c a x).toAdd) k V ∅ := by
  intro f m hf
  obtain ⟨C, hC, hCc, hCu⟩ := exists_cocycle_extension (ι := ι) (X := X) (A := Multiplicative ℚ)
    (fun a x => Multiplicative.ofAdd (m (vertex γ x) * (c a x).toAdd))
    (fun a b x => by rw [vertex_smul, hc, toAdd_mul, mul_add, ofAdd_add])
    fun e => Multiplicative.ofAdd (f e)
  have hC1 : ∀ x, C 1 x = 1 := fun x => by simpa using hC 1 1 x
  have hCinv : ∀ p x, C p⁻¹ (p • x) = (C p x)⁻¹ := fun p x =>
    eq_inv_of_mul_eq_one_left (by rw [← hC, inv_mul_cancel, hC1])
  -- along a path the cocycle takes the value of the cochain
  have hpath : ∀ n x, (C (value γ τ w n) x).toAdd =
      pathSum γ τ w (fun a x => (c a x).toAdd) n x f m := by
    intro n x
    induction n with
    | zero => simp [value, pathSum, hC1]
    | succ n ih =>
      have h0 : pathSum γ τ w (fun a x => (c a x).toAdd) (n + 1) x f m =
          pathSum γ τ w (fun a x => (c a x).toAdd) n x f m + _ := Finset.sum_range_succ _ _
      rw [h0, ← ih, value, hC, hC, toAdd_mul, toAdd_mul, hCc, toAdd_ofAdd]
      have h1 : (C (letterValue τ (w.letter n)) (γ (w.coeff n) • value γ τ w n • x)).toAdd =
          letterSign (w.letter n) * f (edge γ τ w n x) := by
        rcases h : w.letter n with ⟨j, _ | _⟩
        · have h2 := hCinv (τ j) ((τ j)⁻¹ • γ (w.coeff n) • value γ τ w n • x)
          rw [smul_inv_smul, hCu] at h2
          simp only [letterValue, Bool.cond_false, h2, letterSign, edge, edgeOrigin, originShift, h,
            toAdd_inv, toAdd_ofAdd, mul_smul, neg_mul, one_mul]
        · simp only [letterValue, Bool.cond_true, hCu, letterSign, edge, edgeOrigin, originShift, h,
            toAdd_ofAdd, mul_smul, one_mul]
      rw [h1]
      ring
  let φ : MulAction.stabilizer R x₀ →* Multiplicative ℚ :=
    MonoidHom.mk' (fun q => C q x₀) fun p q => by
      rw [Subgroup.coe_mul, hC, show (q : R) • x₀ = x₀ from q.2]
  have hφ1 : φ = 1 := by
    refine hφ φ fun u hu h => ?_
    change C _ _ = 1
    have h1 : C (value γ τ w k) (u • x₀) = 1 :=
      Multiplicative.toAdd.injective ((hpath k _).trans (hf _ hu))
    rw [hC, hC, hV _ hu, hCinv, h1, mul_one, inv_mul_cancel]
  have hstab : ∀ q : R, q • x₀ = x₀ → C q x₀ = 1 := fun q hq =>
    DFunLike.congr_fun hφ1 ⟨q, hq⟩
  -- so the cocycle is the coboundary of a function `h₀`
  choose p hp using htrans
  let h₀ : X → ℚ := fun x => (C (p x) x₀).toAdd
  have hh₀ : ∀ q x, (C q x).toAdd = h₀ (q • x) - h₀ x := by
    intro q x
    have h2 := hC (p (q • x)) ((p (q • x))⁻¹ * (q * p x)) x₀
    have h3 : ((p (q • x))⁻¹ * (q * p x)) • x₀ = x₀ := by
      rw [mul_smul, mul_smul, hp, inv_smul_eq_iff, hp]
    rw [mul_inv_cancel_left, h3, hstab _ h3, mul_one, hC, hp] at h2
    have h4 := congrArg Multiplicative.toAdd h2
    rw [toAdd_mul] at h4
    exact eq_sub_of_add_eq h4
  have hm : ∀ x, ¬ IsFreeAt γ x → m (vertex γ x) = 0 := by
    intro x hx
    obtain ⟨a, ha, hca⟩ := hc2 x hx
    have h1 := hh₀ (γ a) x
    rw [ha, sub_self, hCc, toAdd_ofAdd] at h1
    exact (mul_eq_zero.1 h1).resolve_right hca
  -- the function is constant on the orbits of the coefficient group
  have hinv : ∀ a x, h₀ (γ a • x) = h₀ x := by
    intro a x
    have h1 := hh₀ (γ a) x
    rw [hCc, toAdd_ofAdd] at h1
    refine sub_eq_zero.1 (h1.symm.trans ?_)
    by_cases hx : IsFreeAt γ x
    · rw [hc1 x hx a, toAdd_one, mul_zero]
    · rw [hm x hx, zero_mul]
  have hout : ∀ x : X, h₀ (vertex γ x).out = h₀ x := by
    intro x
    obtain ⟨a, ha⟩ := vertex_eq_iff.1 (vertex_out (vertex γ x))
    rw [← ha, hinv]
  exact ⟨hm, fun o => h₀ o.out, fun e _ => by simp only [hout, ← hh₀, hCu, toAdd_ofAdd]⟩

end Action

section Cone

variable {P : Type*} [Group P]

/-- For a finite set `D` there is a cone that compares every element of `D` with `1`, except those
in a finitely generated subgroup on which a homomorphism to `ℚ` is determined by its value at
`v`. -/
private theorem exists_isCone (v : P) (D : Finset P) :
    ∃ (S : Set P) (Q : Subgroup P), IsCone v S ∧ IsMulFG Q ∧ v ∈ Q ∧
      (∀ φ : Q →* Multiplicative ℚ, (∀ h, φ ⟨v, h⟩ = 1) → φ = 1) ∧
      (∀ d ∈ D, d ∈ Q ∨ d ∈ S ∨ d⁻¹ ∈ S) ∧
      S ⊆ (Subgroup.closure (insert v (D : Set P)) : Set P) := by
  classical
  induction hn : D.card using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    set Q₀ := Subgroup.closure (insert v (D : Set P))
    have hv : v ∈ Q₀ := Subgroup.subset_closure (Set.mem_insert _ _)
    have hD : ∀ d ∈ D, d ∈ Q₀ := fun d hd => Subgroup.subset_closure (Set.mem_insert_of_mem _ hd)
    by_cases h : ∀ φ : Q₀ →* Multiplicative ℚ, (∀ h, φ ⟨v, h⟩ = 1) → φ = 1
    · exact ⟨∅, Q₀, ⟨by simp, by simp, by simp, by simp⟩,
        Subgroup.isMulFG_iff.2 ⟨insert v D, by rw [Finset.coe_insert]⟩, hv, h,
        fun d hd => Or.inl (hD d hd), by simp⟩
    push Not at h
    obtain ⟨φ, hφv, hφ⟩ := h
    -- the elements of `D` in the kernel `N` of `φ` are fewer
    let N : Subgroup P := φ.ker.map Q₀.subtype
    have hN : ∀ {q}, q ∈ N ↔ ∃ h : q ∈ Q₀, φ ⟨q, h⟩ = 1 := fun {q} =>
      ⟨by rintro ⟨⟨q, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨q, h1⟩, h2, rfl⟩⟩
    have hvN : v ∈ N := hN.2 ⟨hv, hφv _⟩
    have hlt : (D.filter (· ∈ N)).card < n := by
      rw [← hn]
      refine Finset.card_lt_card (Finset.filter_ssubset.2 ?_)
      by_contra! hcon
      have h1 : Q₀ ≤ N := (Subgroup.closure_le N).2 (Set.insert_subset hvN hcon)
      exact hφ (MonoidHom.ext fun q => (hN.1 (h1 q.2)).2)
    obtain ⟨S', Q, hS', hQ, hvQ, hφQ, hD', hsub'⟩ := ih _ hlt (D.filter (· ∈ N)) rfl
    have hS'N : S' ⊆ N := hsub'.trans <| (Subgroup.closure_le N).2 <|
      Set.insert_subset hvN fun d hd => (Finset.mem_filter.1 hd).2
    have hNQ : N ≤ Q₀ := Subgroup.map_subtype_le _
    -- add the elements on which `φ` is positive
    let T : Set P := {q | ∃ h : q ∈ Q₀, 0 < (φ ⟨q, h⟩).toAdd}
    have hTl : ∀ a ∈ N, ∀ q, a * q ∈ T ↔ q ∈ T := by
      intro a ha q
      obtain ⟨h1, h2⟩ := hN.1 ha
      have h3 : ∀ hq : q ∈ Q₀, φ ⟨a * q, mul_mem h1 hq⟩ = φ ⟨q, hq⟩ := fun hq => by
        rw [show (⟨a * q, mul_mem h1 hq⟩ : Q₀) = ⟨a, h1⟩ * ⟨q, hq⟩ from rfl, map_mul, h2, one_mul]
      exact ⟨fun ⟨h4, h5⟩ => ⟨(Subgroup.mul_mem_cancel_left _ h1).1 h4, h3 _ ▸ h5⟩,
        fun ⟨h4, h5⟩ => ⟨mul_mem h1 h4, (h3 h4).symm ▸ h5⟩⟩
    have hTr : ∀ a ∈ N, ∀ q, q * a ∈ T ↔ q ∈ T := by
      intro a ha q
      obtain ⟨h1, h2⟩ := hN.1 ha
      have h3 : ∀ hq : q ∈ Q₀, φ ⟨q * a, mul_mem hq h1⟩ = φ ⟨q, hq⟩ := fun hq => by
        rw [show (⟨q * a, mul_mem hq h1⟩ : Q₀) = ⟨q, hq⟩ * ⟨a, h1⟩ from rfl, map_mul, h2, mul_one]
      exact ⟨fun ⟨h4, h5⟩ => ⟨(Subgroup.mul_mem_cancel_right _ h1).1 h4, h3 _ ▸ h5⟩,
        fun ⟨h4, h5⟩ => ⟨mul_mem h4 h1, (h3 h4).symm ▸ h5⟩⟩
    refine ⟨S' ∪ T, Q, ⟨?_, ?_, fun a => or_congr (hS'.mul_mem_iff a) (hTr v hvN a),
      fun a => or_congr (hS'.inv_mul_mem_iff a) (hTl _ (inv_mem hvN) a)⟩, hQ, hvQ, hφQ, ?_, ?_⟩
    · rintro a (ha | ha) b (hb | hb)
      · exact Or.inl (hS'.mul_mem a ha b hb)
      · exact Or.inr ((hTl a (hS'N ha) b).2 hb)
      · exact Or.inr ((hTr b (hS'N hb) a).2 ha)
      · obtain ⟨ha, ha'⟩ := ha
        obtain ⟨hb, hb'⟩ := hb
        refine Or.inr ⟨mul_mem ha hb, ?_⟩
        rw [show (⟨a * b, mul_mem ha hb⟩ : Q₀) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, toAdd_mul]
        exact add_pos ha' hb'
    · rintro (h | ⟨h, h'⟩)
      · exact hS'.one_notMem h
      · rw [show φ ⟨1, h⟩ = 1 from map_one φ] at h'
        exact lt_irrefl _ h'
    · intro d hd
      by_cases h1 : d ∈ N
      · exact (hD' d (Finset.mem_filter.2 ⟨hd, h1⟩)).imp_right (Or.imp Or.inl Or.inl)
      · right
        have h2 : (φ ⟨d, hD d hd⟩).toAdd ≠ 0 := fun h3 => h1 (hN.2 ⟨_, h3⟩)
        rcases lt_or_gt_of_ne h2 with h3 | h3
        · refine Or.inr (Or.inr ⟨inv_mem (hD d hd), ?_⟩)
          rw [show (⟨d⁻¹, inv_mem (hD d hd)⟩ : Q₀) = ⟨d, hD d hd⟩⁻¹ from rfl, map_inv, toAdd_inv]
          exact neg_pos.2 h3
        · exact Or.inl (Or.inr ⟨hD d hd, h3⟩)
    · exact Set.union_subset (hS'N.trans hNQ) fun q hq => hq.1

/-- The subgroup `Q` is finitely generated, and a homomorphism from `Q` to `ℚ` is trivial if it
vanishes on certain finitely many conjugates of `v` in `Q`. -/
private def IsKilledBy (v : P) (Q : Subgroup P) : Prop :=
  IsMulFG Q ∧ ∃ U : Finset P, (∀ u ∈ U, u⁻¹ * v * u ∈ Q) ∧
    ∀ φ : Q →* Multiplicative ℚ, (∀ u ∈ U, ∀ h, φ ⟨u⁻¹ * v * u, h⟩ = 1) → φ = 1

private theorem smul_mk_eq {v u : P} {Q : Subgroup P} (h : u⁻¹ * v * u ∈ Q) :
    v • (QuotientGroup.mk u : P ⧸ Q) = QuotientGroup.mk u := by
  rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq, smul_eq_mul, ← mul_assoc]
  exact h

end Cone

section Key

variable {w : Word G ι} {k : ℕ}

open Classical in
/-- If the homomorphisms from `Q` to `ℚ` are detected by conjugates of the value of `w`, the
corresponding closed paths in the cosets of `Q` are rigid. -/
private theorem exists_isRigid_quotient (hG : IsLocallyIndicable G) {Q : Subgroup R}
    (hQ : IsMulFG Q) {U : Finset R} (hU : ∀ u ∈ U, u⁻¹ * value γ τ w k * u ∈ Q)
    (hφ : ∀ φ : Q →* Multiplicative ℚ,
      (∀ u ∈ U, ∀ h, φ ⟨u⁻¹ * value γ τ w k * u, h⟩ = 1) → φ = 1) :
    ∃ c : G → R ⧸ Q → ℚ, IsRigid γ τ w c k (U.image QuotientGroup.mk) ∅ := by
  have hstab : MulAction.stabilizer R (QuotientGroup.mk 1 : R ⧸ Q) = Q :=
    MulAction.stabilizer_quotient Q
  have hmk : ∀ p : R, p • (QuotientGroup.mk 1 : R ⧸ Q) = QuotientGroup.mk p := fun p => by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  obtain ⟨c, hc, hc1, hc2⟩ := exists_detecting_cocycle (ι := ι) (X := R ⧸ Q) hG fun x => by
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← hmk, MulAction.stabilizer_smul_eq_stabilizer_map_conj, hstab]
    infer_instance
  refine ⟨_, isRigid_of_hom_eq_one (x₀ := QuotientGroup.mk 1) (fun x => ?_) (fun x hx => ?_)
    (fun φ hφ' => ?_) hc hc1 hc2⟩
  · obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨p, hmk p⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact smul_mk_eq (hU u hu)
  · let e := MulEquiv.subgroupCongr hstab
    have h1 := hφ (φ.comp e.symm.toMonoidHom) fun u hu h => hφ' u
      (by rw [hmk]; exact Finset.mem_image_of_mem _ hu) (by rw [hstab]; exact h)
    ext q
    simpa using DFunLike.congr_fun h1 (e q)

/-- Some cone compares the steps of a cyclically reduced word with their minimal period. -/
private theorem exists_compares (hG : IsLocallyIndicable G) (hw : w.IsCyclic k) :
    ∃ S, IsCone (value γ τ w k) S ∧ Compares γ τ w k S := by
  classical
  let E := edgeOrigin γ τ w
  obtain ⟨S, Q, hS, hQ, hv, hφ, hD, -⟩ := exists_isCone (value γ τ w k)
    ((Finset.range k ×ˢ Finset.range k).image fun p => (E p.2)⁻¹ * E p.1)
  refine ⟨S, hS, fun a b hab => ?_⟩
  have hv' : (1 : R)⁻¹ * value γ τ w k * 1 ∈ Q := by simpa using hv
  obtain ⟨c, hR⟩ := exists_isRigid_quotient (w := w) (k := k) hG hQ (U := {1}) (by simpa using hv)
    fun φ h => hφ φ fun h' => by simpa using h 1 (Finset.mem_singleton_self 1) hv'
  rw [Finset.image_singleton] at hR
  have h1 := hD ((E (b % k))⁻¹ * E (a % k)) (Finset.mem_image.2 ⟨(a % k, b % k),
    Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hw.pos),
      Finset.mem_range.2 (Nat.mod_lt _ hw.pos)⟩, rfl⟩)
  rw [mul_inv_rev, inv_inv, hS.mem_mod hw, hS.mem_mod hw] at h1
  refine h1.imp_left fun h1 => ?_
  have h2 : edge γ τ w (a % k) (QuotientGroup.mk 1 : R ⧸ Q) =
      edge γ τ w (b % k) (QuotientGroup.mk 1) := by
    have hl : ∀ n, w.letter (n % k) = w.letter n :=
      (show Periodic w.letter k from hw.letter_add).map_mod_nat
    refine Prod.ext ?_ (by simp only [edge, hl, hab])
    change E (a % k) • _ = E (b % k) • _
    rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq]
    simpa using h1
  exact (Nat.mod_modEq a k).symm.trans
    ((modEq_of_edge_eq hw (smul_mk_eq hv') hR h2).trans (Nat.mod_modEq b k))

/-- A subgroup killed by the value of a cyclically reduced word contains no nontrivial
coefficient. -/
private theorem IsKilledBy.eq_one (hG : IsLocallyIndicable G) (hw : w.IsCyclic k)
    {Q : Subgroup R} (hQ : IsKilledBy (value γ τ w k) Q) {a : G} (ha : γ a ∈ Q) : a = 1 := by
  classical
  obtain ⟨hfg, U, hU, hφ⟩ := hQ
  obtain ⟨S, hS, hc⟩ := exists_compares hG hw
  obtain ⟨c, hR⟩ := exists_isRigid_quotient hG hfg hU hφ
  refine isFreeAt_of_isRigid hw hS hc _ (fun x hx => ?_) ∅ (by simp) hR
    (QuotientGroup.mk 1 : R ⧸ Q) a ?_
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact smul_mk_eq (hU u hu)
  · rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq]
    simpa using ha

end Key

section Killed

variable {P : Type*} [Group P]

private theorem hom_eq_one_of_sup {A B : Subgroup P} {M : Type*} [Group M] (φ : ↥(A ⊔ B) →* M)
    (hA : ∀ a ∈ A, ∀ h, φ ⟨a, h⟩ = 1) (hB : ∀ b ∈ B, ∀ h, φ ⟨b, h⟩ = 1) : φ = 1 := by
  have h1 : A ⊔ B ≤ φ.ker.map (A ⊔ B).subtype := sup_le
    (fun a ha => ⟨⟨a, Subgroup.mem_sup_left ha⟩, hA a ha _, rfl⟩)
    fun b hb => ⟨⟨b, Subgroup.mem_sup_right hb⟩, hB b hb _, rfl⟩
  ext ⟨q, hq⟩
  obtain ⟨⟨q', hq'⟩, h2, rfl⟩ := h1 hq
  exact h2

private theorem hom_eq_one_of_le {v : P} {Q Q' : Subgroup P} (hle : Q ≤ Q') {U : Finset P}
    (hφ : ∀ φ : Q →* Multiplicative ℚ, (∀ u ∈ U, ∀ h, φ ⟨u⁻¹ * v * u, h⟩ = 1) → φ = 1)
    (φ : Q' →* Multiplicative ℚ) (h : ∀ u ∈ U, ∀ h, φ ⟨u⁻¹ * v * u, h⟩ = 1) :
    ∀ a ∈ Q, ∀ h, φ ⟨a, h⟩ = 1 := by
  intro a ha h'
  have h1 := hφ (φ.comp (Subgroup.inclusion hle)) fun u hu h2 => h u hu (hle h2)
  exact DFunLike.congr_fun h1 ⟨a, ha⟩

private theorem IsKilledBy.sup {v : P} {Q₁ Q₂ : Subgroup P} (h₁ : IsKilledBy v Q₁)
    (h₂ : IsKilledBy v Q₂) : IsKilledBy v (Q₁ ⊔ Q₂) := by
  classical
  obtain ⟨hf₁, U₁, hU₁, hφ₁⟩ := h₁
  obtain ⟨hf₂, U₂, hU₂, hφ₂⟩ := h₂
  refine ⟨inferInstance, U₁ ∪ U₂, fun u hu => ?_, fun φ hφ => hom_eq_one_of_sup φ
    (hom_eq_one_of_le le_sup_left hφ₁ φ fun u hu => hφ u (Finset.mem_union_left _ hu))
    (hom_eq_one_of_le le_sup_right hφ₂ φ fun u hu => hφ u (Finset.mem_union_right _ hu))⟩
  rcases Finset.mem_union.1 hu with hu | hu
  · exact Subgroup.mem_sup_left (hU₁ u hu)
  · exact Subgroup.mem_sup_right (hU₂ u hu)

private theorem isKilledBy_bot (v : P) : IsKilledBy v ⊥ :=
  ⟨inferInstance, ∅, by simp, fun φ _ => MonoidHom.ext fun q => by
    rw [Subsingleton.elim q 1, map_one, map_one]⟩

private theorem isKilledBy_zpowers (v : P) : IsKilledBy v (Subgroup.zpowers v) := by
  refine ⟨inferInstance, {1}, by simp, fun φ hφ => ?_⟩
  ext ⟨q, hq⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hq
  have h1 : φ ⟨v, Subgroup.mem_zpowers v⟩ = 1 := by
    simpa using hφ 1 (Finset.mem_singleton_self 1) (by simp)
  rw [show (⟨v ^ n, hq⟩ : Subgroup.zpowers v) = ⟨v, Subgroup.mem_zpowers v⟩ ^ n from rfl, map_zpow,
    h1, one_zpow]
  rfl

private theorem IsKilledBy.conj {v : P} {Q : Subgroup P} (h : IsKilledBy v Q) (p : P) :
    IsKilledBy v (Q.map (MulAut.conj p).toMonoidHom) := by
  classical
  obtain ⟨hf, U, hU, hφ⟩ := h
  have hconj : ∀ u, (u * p⁻¹)⁻¹ * v * (u * p⁻¹) = MulAut.conj p (u⁻¹ * v * u) := fun u => by
    rw [MulAut.conj_apply]
    group
  refine ⟨inferInstance, U.image (· * p⁻¹), fun u hu => ?_, fun φ h => ?_⟩
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hu
    exact ⟨_, hU u' hu', (hconj u').symm⟩
  · have h1 := hφ (φ.comp ((MulAut.conj p).toMonoidHom.subgroupMap Q)) fun u hu h2 => by
      rw [← h (u * p⁻¹) (Finset.mem_image_of_mem _ hu) ⟨_, h2, (hconj u).symm⟩]
      exact congrArg φ (Subtype.ext (hconj u).symm)
    ext ⟨_, q, hq, rfl⟩
    exact DFunLike.congr_fun h1 ⟨q, hq⟩

/-- The union of the subgroups killed by `v`. -/
private def killedSubgroup (v : P) : Subgroup P where
  carrier := {p | ∃ Q, IsKilledBy v Q ∧ p ∈ Q}
  one_mem' := ⟨⊥, isKilledBy_bot v, one_mem _⟩
  mul_mem' := by
    rintro a b ⟨Q₁, h₁, ha⟩ ⟨Q₂, h₂, hb⟩
    exact ⟨_, h₁.sup h₂, mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)⟩
  inv_mem' := by
    rintro a ⟨Q, h, ha⟩
    exact ⟨Q, h, inv_mem ha⟩

private instance instNormalKilledSubgroup (v : P) : (killedSubgroup v).Normal := ⟨by
  rintro a ⟨Q, h, ha⟩ p
  exact ⟨_, h.conj p, ⟨a, ha, rfl⟩⟩⟩

private theorem mem_killedSubgroup (v : P) : v ∈ killedSubgroup v :=
  ⟨_, isKilledBy_zpowers v, Subgroup.mem_zpowers v⟩

/-- If a set detects the homomorphisms from a finitely generated group to `ℚ`, then finitely many
of its elements do. -/
private theorem exists_finset_detecting {A : Type*} [Group A] [IsMulFG A] {N : Set A}
    (hN : ∀ φ : A →* Multiplicative ℚ, (∀ n ∈ N, φ n = 1) → φ = 1) :
    ∃ F : Finset A, (F : Set A) ⊆ N ∧
      ∀ φ : A →* Multiplicative ℚ, (∀ n ∈ F, φ n = 1) → φ = 1 := by
  classical
  obtain ⟨T, hT⟩ := Group.exists_of_isMulFG (G := A)
  let ev : A → (Additive A →+ ℚ) →ₗ[ℚ] ℚ := fun a =>
    { toFun := fun φ => φ (Additive.ofMul a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin : FiniteDimensional ℚ (Additive A →+ ℚ) := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun t : T => ev t) fun φ ψ h => ?_
    exact AddMonoidHom.toMultiplicativeRight.injective <| MonoidHom.eq_of_eqOn_dense hT
      fun t ht => congrArg Multiplicative.ofAdd (congrFun h ⟨t, ht⟩)
  -- a minimal space of homomorphisms vanishing on finitely many elements of `N`
  let W : Finset A → Submodule ℚ (Additive A →+ ℚ) := fun F => ⨅ n ∈ F, LinearMap.ker (ev n)
  have hW : ∀ F φ, φ ∈ W F ↔ ∀ n ∈ F, φ (Additive.ofMul n) = 0 := fun F φ => by simp [W, ev]
  obtain ⟨-, ⟨F, hF, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    {s | ∃ F : Finset A, (F : Set A) ⊆ N ∧ W F = s} ⟨_, ∅, by simp, rfl⟩
  refine ⟨F, hF, fun φ hφ => hN φ fun n hn => ?_⟩
  have h1 : MonoidHom.toAdditiveLeft φ ∈ W F := (hW _ _).2 hφ
  have h2 : W (insert n F) ≤ W F := fun ψ hψ => (hW _ _).2 fun m hm =>
    (hW _ _).1 hψ m (Finset.mem_insert_of_mem hm)
  have h3 : W (insert n F) = W F := by
    refine h2.eq_of_not_lt fun h => hmin _ ⟨insert n F, ?_, rfl⟩ h
    rw [Finset.coe_insert]
    exact Set.insert_subset hn hF
  rw [← h3] at h1
  exact (hW _ _).1 h1 n (Finset.mem_insert_self n F)

/-- The quotient by the union of the subgroups killed by `v` is locally indicable. -/
private theorem isLocallyIndicable_quotient (v : P) :
    IsLocallyIndicable (P ⧸ killedSubgroup v) := by
  classical
  intro H hH hne
  by_contra! hcon
  refine hne ?_
  -- a finitely generated subgroup `A` with image `H`
  obtain ⟨T, hT⟩ := Subgroup.isMulFG_iff.1 hH
  let A := Subgroup.closure ((T.image Quotient.out : Finset P) : Set P)
  have hA : A.map (QuotientGroup.mk' (killedSubgroup v)) = H := by
    rw [MonoidHom.map_closure, ← hT]
    congr 1
    ext x
    simp [Set.mem_image]
  have hAfg : IsMulFG A := Subgroup.isMulFG_iff.2 ⟨_, rfl⟩
  let π : A →* H := ((QuotientGroup.mk' (killedSubgroup v)).comp A.subtype).codRestrict H fun a =>
    hA ▸ Subgroup.mem_map_of_mem _ a.2
  have hπ : Surjective π := by
    rintro ⟨x, hx⟩
    rw [← hA] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨⟨a, ha⟩, rfl⟩
  -- finitely many elements killed by `v` detect the homomorphisms from `A` to `ℚ`
  obtain ⟨F, hF, hF'⟩ := exists_finset_detecting (A := A) (N := {a | (a : P) ∈ killedSubgroup v})
    fun φ hφ => by
      let ψ := MonoidHom.liftOfSurjective π hπ ⟨φ, fun a ha => hφ a
        ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val (MonoidHom.mem_ker.1 ha)))⟩
      have h1 : ψ.comp π = φ := MonoidHom.liftOfRightInverse_comp π _ _ _
      rw [← h1, hcon ψ, MonoidHom.one_comp]
  have hQ : ∀ F : Finset A, (F : Set A) ⊆ {a | (a : P) ∈ killedSubgroup v} →
      ∃ Q, IsKilledBy v Q ∧ ∀ a ∈ F, (a : P) ∈ Q := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨⊥, isKilledBy_bot v, by simp⟩
    | insert a F _ ih =>
      intro h
      rw [Finset.coe_insert, Set.insert_subset_iff] at h
      obtain ⟨Q₁, h₁, h₁'⟩ := h.1
      obtain ⟨Q₂, h₂, h₂'⟩ := ih h.2
      refine ⟨Q₁ ⊔ Q₂, h₁.sup h₂, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Subgroup.mem_sup_left h₁'
      · exact Subgroup.mem_sup_right (h₂' b hb)
  obtain ⟨Q, ⟨hQf, U, hU, hφ⟩, hFQ⟩ := hQ F hF
  have hdie : IsKilledBy v (A ⊔ Q) := by
    refine ⟨inferInstance, U, fun u hu => Subgroup.mem_sup_right (hU u hu), fun φ h => ?_⟩
    have h1 := hom_eq_one_of_le le_sup_right hφ φ h
    refine hom_eq_one_of_sup φ (fun a ha h2 => ?_) h1
    have h3 := hF' (φ.comp (Subgroup.inclusion le_sup_left)) fun b hb =>
      h1 b (hFQ b hb) (Subgroup.mem_sup_left b.2)
    exact DFunLike.congr_fun h3 ⟨a, ha⟩
  rw [← hA, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact fun a ha => ⟨_, hdie, Subgroup.mem_sup_left ha⟩

end Killed

end LocallyIndicable

/-! ### Elements of the free product and cyclically reduced words -/

section Reduction

variable {G ι P : Type*} [Group G] [Group P] (i : G →* P) (t : ι → P)

/-- The word without its first `s` syllables. -/
private def Word.shift (w : Word G ι) (s : ℕ) : Word G ι where
  coeff n := w.coeff (n + s)
  letter n := w.letter (n + s)

private theorem value_add_eq (w : Word G ι) (a b : ℕ) :
    value i t w (a + b) = value i t (w.shift b) a * value i t w b := by
  induction a with
  | zero => simp [value]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring, value, value, ih]
    simp only [mul_assoc, Word.shift]

private theorem value_congr {w w' : Word G ι} {n : ℕ} (hg : ∀ m < n, w.coeff m = w'.coeff m)
    (hl : ∀ m < n, w.letter m = w'.letter m) : value i t w n = value i t w' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value, value, hg n (by omega), hl n (by omega),
      ih (fun m hm => hg m (by omega)) fun m hm => hl m (by omega)]

/-- A coefficient on the right is absorbed by the first syllable. -/
private theorem exists_value_eq_mul_coeff (w : Word G ι) (n : ℕ) (a : G) :
    ∃ w' : Word G ι, value i t w (n + 1) * i a = value i t w' (n + 1) := by
  refine ⟨⟨update w.coeff 0 (w.coeff 0 * a), w.letter⟩, ?_⟩
  rw [value_add_eq, value_add_eq i t ⟨_, _⟩, mul_assoc]
  congr 1
  simp [value, mul_assoc]

/-- A word whose second syllable cancels the first letter has a shorter value. -/
private theorem value_two_of_cancel {w : Word G ι} (hc : w.coeff 1 = 1)
    (hl : w.letter 1 = invLetter (w.letter 0)) : value i t w 2 = i (w.coeff 0) := by
  simp only [value, hc, hl, map_one, mul_one]
  rcases w.letter 0 with ⟨j, _ | _⟩ <;> simp [invLetter, letterValue]

/-- The free product of the coefficient group with the free group on the unknowns. -/
local notation "R" => Monoid.Coprod G (FreeGroup ι)

/-- The embedding of the coefficient group. -/
local notation "γ" => coeffHom G ι

/-- The unknowns. -/
local notation "τ" => unknown G

/-- Every element of the free product is a coefficient times the value of a word. -/
private theorem exists_eq_coeff_mul_value [Nonempty ι] (v : R) :
    ∃ (a : G) (n : ℕ) (w : Word G ι), v = γ a * value γ τ w n := by
  let M : R → Prop := fun v => ∃ (a : G) (n : ℕ) (w : Word G ι), v = γ a * value γ τ w n
  have hcoeff : ∀ (b : G) (v : R), M v → M (γ b * v) := by
    rintro b _ ⟨a, n, w, rfl⟩
    exact ⟨b * a, n, w, by rw [map_mul, mul_assoc]⟩
  have hletter : ∀ (c : ι × Bool) (v : R), M v → M (letterValue τ c * v) := by
    rintro c _ ⟨a, n, w, rfl⟩
    refine ⟨1, n + 1, ⟨update w.coeff n a, update w.letter n c⟩, ?_⟩
    rw [map_one, one_mul, value]
    simp only [update_self]
    rw [mul_assoc]
    congr 2
    exact value_congr _ _ (fun m hm => (update_of_ne hm.ne _ _).symm)
      fun m hm => (update_of_ne hm.ne _ _).symm
  have key : ∀ u v : R, M v → M (u * v) := by
    intro u
    induction u using Monoid.Coprod.induction_on with
    | inl b => exact hcoeff b
    | inr u =>
      induction u using FreeGroup.induction_on with
      | one => exact fun v hv => by simpa using hv
      | of j => exact hletter (j, true)
      | inv_of j _ => exact fun v hv => by simpa [letterValue] using hletter (j, false) v hv
      | mul x y hx hy => exact fun v hv => by rw [map_mul, mul_assoc]; exact hx _ (hy v hv)
    | mul x y hx hy => exact fun v hv => by rw [mul_assoc]; exact hx _ (hy v hv)
  simpa using key v 1
    ⟨1, 0, ⟨fun _ => 1, fun _ => (Classical.arbitrary ι, true)⟩, by simp [value]⟩

private theorem apply_add_mod {α : Type*} {f : ℕ → α} {d e : ℕ} (hd : ∀ m, f (m + d) = f m)
    (he : ∀ m, f (m + e) = f m) (m : ℕ) : f (m + e % d) = f m := by
  have h : f (m + e % d + e / d * d) = f (m + e % d) := by
    simpa using (show Periodic f d from hd).nat_mul (e / d) (m + e % d)
  rw [← h, add_assoc, Nat.mod_add_div', he]

/-- An element of the free product that is not conjugate to a coefficient is conjugate to a power of
the value of a cyclically reduced word. -/
private theorem exists_isCyclic {v : R} (hv : ∀ a : G, ¬ IsConj v (γ a)) :
    ∃ (w : Word G ι) (k m : ℕ), w.IsCyclic k ∧ IsConj v (value γ τ w k ^ m) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    have h1 : ∀ v : R, ∃ a, v = γ a := by
      intro v
      induction v using Monoid.Coprod.induction_on with
      | inl a => exact ⟨a, rfl⟩
      | inr u => exact ⟨1, by rw [Subsingleton.elim u 1, map_one, map_one]⟩
      | mul x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a * b, (map_mul _ _ _).symm⟩
    obtain ⟨a, rfl⟩ := h1 v
    exact hv a (IsConj.refl _)
  -- take a shortest word with value conjugate to `v`
  have hex : ∃ n, ∃ w : Word G ι, IsConj v (value γ τ w n) := by
    obtain ⟨a, n, w, rfl⟩ := exists_eq_coeff_mul_value v
    rcases n with _ | n
    · exact absurd (by rw [value, mul_one]) (hv a)
    · obtain ⟨w', hw'⟩ := exists_value_eq_mul_coeff γ τ w n a
      exact ⟨n + 1, w', hw' ▸ isConj_iff.2 ⟨(γ a)⁻¹, by group⟩⟩
  obtain ⟨w₀, h₀⟩ := Nat.find_spec hex
  have hmin : ∀ n < Nat.find hex, ∀ w : Word G ι, ¬ IsConj v (value γ τ w n) :=
    fun n hn w h => Nat.find_min hex hn ⟨w, h⟩
  set n := Nat.find hex
  have hn0 : 0 < n := by
    refine Nat.pos_of_ne_zero fun h => hv 1 ?_
    rw [h] at h₀
    simpa [value] using h₀
  -- repeat it periodically
  let w : Word G ι := ⟨fun m => w₀.coeff (m % n), fun m => w₀.letter (m % n)⟩
  have hg : ∀ m, w.coeff (m + n) = w.coeff m := fun m => by simp [w]
  have hl : ∀ m, w.letter (m + n) = w.letter m := fun m => by simp [w]
  have h1 : IsConj v (value γ τ w n) := by
    rwa [value_congr (w' := w₀) _ _ (fun m hm => by simp [w, Nat.mod_eq_of_lt hm])
      fun m hm => by simp [w, Nat.mod_eq_of_lt hm]]
  -- a cancellation would shorten a rotation of it
  have hred : ∀ m, w.coeff (m + 1) = 1 → w.letter (m + 1) ≠ invLetter (w.letter m) := by
    intro m hgm hlm
    have h2 : IsConj v (value γ τ (w.shift m) n) := by
      refine h1.trans (isConj_iff.2 ⟨value γ τ w m, ?_⟩)
      rw [mul_inv_eq_iff_eq_mul, ← value_add_of_periodic _ _ _ hg hl, add_comm, value_add_eq]
    have hn2 : n ≠ 1 := fun h => by
      have := hl m
      rw [h, hlm] at this
      exact invLetter_ne _ this
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have h3 : value γ τ (w.shift m) 2 = γ ((w.shift m).coeff 0) :=
      value_two_of_cancel _ _ (by simpa [Word.shift, add_comm] using hgm)
        (by simpa [Word.shift, add_comm] using hlm)
    rw [hn', value_add_eq, h3] at h2
    rcases n' with _ | n'
    · exact hv _ (by simpa [value] using h2)
    · obtain ⟨w', hw'⟩ := exists_value_eq_mul_coeff γ τ ((w.shift m).shift 2) n'
        ((w.shift m).coeff 0)
      exact hmin (n' + 1) (by omega) w' (hw' ▸ h2)
  -- pass to its minimal period
  have hper : ∃ d, 0 < d ∧ (∀ m, w.coeff (m + d) = w.coeff m) ∧
    ∀ m, w.letter (m + d) = w.letter m := ⟨n, hn0, hg, hl⟩
  obtain ⟨hd0, hdg, hdl⟩ := Nat.find_spec hper
  set d := Nat.find hper
  have hdvd : ∀ e, 0 < e → (∀ m, w.coeff (m + e) = w.coeff m) →
      (∀ m, w.letter (m + e) = w.letter m) → d ∣ e := by
    intro e _ heg hel
    exact Nat.dvd_of_mod_eq_zero <| by_contra fun h => Nat.find_min hper (Nat.mod_lt e hd0)
      ⟨Nat.pos_of_ne_zero h, apply_add_mod hdg heg, apply_add_mod hdl hel⟩
  have hw : w.IsCyclic d := ⟨hd0, hdg, hdl, hred, hdvd⟩
  obtain ⟨e, he⟩ := hdvd n hn0 hg hl
  refine ⟨w, d, e, hw, ?_⟩
  have hpow : ∀ m, value γ τ w (d * m) = value γ τ w d ^ m := by
    intro m
    induction m with
    | zero => simp [value]
    | succ m ih => rw [Nat.mul_succ, hw.value_add, ih, pow_succ]
  rwa [← hpow, ← he]

end Reduction

/-! ### Solving equations over locally indicable groups -/

section Solutions

open Monoid.Coprod

/-- The value of an element of the free product when `φ` embeds the coefficients and the unknowns
take the values `x`. -/
private abbrev evalAt {G H ι : Type*} [Group G] [Group H] (φ : G →* H) (x : ι → H) :
    Monoid.Coprod G (FreeGroup ι) →* H :=
  lift φ (FreeGroup.lift x)

private theorem comp_evalAt {G H K ι : Type*} [Group G] [Group H] [Group K] (φ : G →* H)
    (ψ : H →* K) (x : ι → H) : ψ.comp (evalAt φ x) = evalAt (ψ.comp φ) fun j => ψ (x j) := by
  refine hom_ext ?_ ?_
  · ext a; simp
  · ext j; simp

private theorem evalAt_value {G H ι : Type*} [Group G] [Group H] (φ : G →* H) (x : ι → H)
    (w : Word G ι) (n : ℕ) :
    evalAt φ x (value (coeffHom G ι) (unknown G) w n) = value φ x w n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, value, map_mul, map_mul, ih]
    congr 2
    rcases w.letter n with ⟨j, _ | _⟩ <;> simp [letterValue]

private theorem value_comp {G H K ι : Type*} [Group G] [Group H] [Group K] (φ : G →* H)
    (ψ : H →* K) (x : ι → K) (w : Word G ι) (n : ℕ) :
    value (ψ.comp φ) x w n = value ψ x ⟨fun m => φ (w.coeff m), w.letter⟩ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [value, value, ih]; rfl

/-- A countable locally indicable group containing `G`. -/
private structure Extension (G : Type) [Group G] where
  /-- The larger group. -/
  H : Type
  [group : Group H]
  [countable : Countable H]
  isLocallyIndicable : IsLocallyIndicable H
  /-- The embedding of `G`. -/
  φ : G →* H
  injective : Injective φ

attribute [local instance] Extension.group Extension.countable

/-- An equation given by a cyclically reduced word over a countable locally indicable group has a
solution in a larger one. -/
private theorem exists_extension_of_isCyclic {G ι : Type} [Group G] [Countable G] [Countable ι]
    (hG : IsLocallyIndicable G) {w : Word G ι} {k : ℕ} (hw : w.IsCyclic k) :
    ∃ (E : Extension G) (x : ι → E.H),
      evalAt E.φ x (value (coeffHom G ι) (unknown G) w k) = 1 := by
  let N := killedSubgroup (value (coeffHom G ι) (unknown G) w k)
  have hc : Countable (Monoid.Coprod G (FreeGroup ι)) := mk_surjective.countable
  refine ⟨⟨Monoid.Coprod G (FreeGroup ι) ⧸ N, isLocallyIndicable_quotient _,
    (QuotientGroup.mk' N).comp (coeffHom G ι), ?_⟩, fun j => QuotientGroup.mk' N (unknown G j), ?_⟩
  · refine (injective_iff_map_eq_one _).2 fun a ha => ?_
    obtain ⟨Q, hQ, haQ⟩ := (QuotientGroup.eq_one_iff _).1 ha
    exact hQ.eq_one hG hw haQ
  · have h1 : evalAt ((QuotientGroup.mk' N).comp (coeffHom G ι))
        (fun j => QuotientGroup.mk' N (unknown G j)) = QuotientGroup.mk' N := by
      refine hom_ext ?_ ?_
      · ext a; simp
      · ext j; simp
    exact (DFunLike.congr_fun h1 _).trans ((QuotientGroup.eq_one_iff _).2 (mem_killedSubgroup _))

/-- A countable locally indicable group that contains `G` can be enlarged so that a given equation
over `G` has a solution. -/
private theorem exists_solution {G : Type} [Group G] (E : Extension G) {n : ℕ}
    (v : Monoid.Coprod G (FreeGroup (Fin n))) :
    ∃ (E' : Extension G) (f : E.H →* E'.H), Injective f ∧ f.comp E.φ = E'.φ ∧
      ((∀ a : G, ¬ IsConj v (inl a)) → ∃ x, evalAt E'.φ x v = 1) := by
  by_cases hv : ∀ a : G, ¬ IsConj v (inl a)
  swap
  · exact ⟨E, MonoidHom.id _, injective_id, MonoidHom.id_comp _, fun h => absurd h hv⟩
  obtain ⟨w, k, m, hw, hconj⟩ := exists_isCyclic hv
  obtain ⟨E', x, hx⟩ := exists_extension_of_isCyclic (ι := Fin n) E.isLocallyIndicable
    (w := ⟨fun m => E.φ (w.coeff m), w.letter⟩) (k := k)
    ⟨hw.pos, fun m => congrArg E.φ (hw.coeff_add m), hw.letter_add,
      fun m hm => hw.reduced m (E.injective (hm.trans (map_one _).symm)),
      fun d hd h1 h2 => hw.dvd d hd (fun m => E.injective (h1 m)) h2⟩
  refine ⟨⟨E'.H, E'.isLocallyIndicable, E'.φ.comp E.φ, E'.injective.comp E.injective⟩, E'.φ,
    E'.injective, rfl, fun _ => ⟨x, ?_⟩⟩
  have h1 : evalAt (E'.φ.comp E.φ) x (value (coeffHom G (Fin n)) (unknown G) w k) = 1 := by
    rw [evalAt_value, value_comp, ← evalAt_value, hx]
  have h2 := (evalAt (E'.φ.comp E.φ) x).map_isConj hconj
  rw [map_pow, h1, one_pow] at h2
  exact isConj_one_left.1 h2

/-- The union of a chain of countable locally indicable groups is countable and locally
indicable. -/
private theorem exists_union (H : ℕ → Type) [∀ n, Group (H n)] [∀ n, Countable (H n)]
    (hH : ∀ n, IsLocallyIndicable (H n)) (f : ∀ n, H n →* H (n + 1))
    (hf : ∀ n, Injective (f n)) :
    ∃ (L : Type) (_ : Group L) (_ : Countable L) (_ : IsLocallyIndicable L) (ψ : ∀ n, H n →* L),
      (∀ n, Injective (ψ n)) ∧ (∀ n, (ψ (n + 1)).comp (f n) = ψ n) ∧ ∀ y, ∃ n a, ψ n a = y := by
  let F : ∀ m n, m ≤ n → H m →* H n := fun m n h =>
    @Nat.leRecOn (fun n => H m →* H n) m n h (fun {n} φ => (f n).comp φ) (MonoidHom.id _)
  have hF0 : ∀ m, F m m le_rfl = MonoidHom.id _ := fun m => Nat.leRecOn_self _
  have hF1 : ∀ m n (h : m ≤ n), F m (n + 1) (h.trans n.le_succ) = (f n).comp (F m n h) :=
    fun m n h => Nat.leRecOn_succ h _
  have hF2 : ∀ m n k (hmn : m ≤ n) (hnk : n ≤ k), (F n k hnk).comp (F m n hmn) =
      F m k (hmn.trans hnk) := by
    intro m n k hmn hnk
    induction hnk with
    | refl => rw [hF0, MonoidHom.id_comp]
    | step hnk ih => rw [hF1 _ _ hnk, MonoidHom.comp_assoc, ih, hF1 _ _ (hmn.trans hnk)]
  have hFinj : ∀ m n (h : m ≤ n), Injective (F m n h) := by
    intro m n h
    induction h with
    | refl => rw [hF0]; exact injective_id
    | step h ih => rw [hF1 _ _ h]; exact (hf _).comp ih
  have hsys : DirectedSystem H (fun _ _ h => F _ _ h) :=
    { map_self := fun m x => by rw [hF0]; rfl
      map_map := fun k n m hmn hnk x => DFunLike.congr_fun (hF2 _ _ _ hmn hnk) x }
  let ψ : ∀ n, H n →* DirectLimit H F := fun n =>
    { toFun := fun a => ⟦⟨n, a⟩⟧
      map_one' := (DirectLimit.one_def n).symm
      map_mul' := fun a b => (DirectLimit.mul_def n a b).symm }
  have hψinj : ∀ n, Injective (ψ n) := fun n => DirectLimit.mk_injective F hFinj n
  have hψF : ∀ m n (h : m ≤ n) a, ψ n (F m n h a) = ψ m a := fun m n h a =>
    DirectLimit.mk_apply m n a h
  have hψ : ∀ y, ∃ n a, ψ n a = y := fun y => by
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk F y
    exact ⟨n, a, rfl⟩
  refine ⟨DirectLimit H F, inferInstance, inferInstance, ?_, ψ, hψinj, fun n => ?_, hψ⟩
  · intro K hK hne
    classical
    obtain ⟨T, rfl⟩ := Subgroup.isMulFG_iff.1 hK
    -- the generators come from a single group of the chain
    obtain ⟨n, hn⟩ : ∃ n, ∀ y ∈ T, ∃ a, ψ n a = y := by
      clear hK hne
      induction T using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert y T _ ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, b, hb⟩ := hψ y
        refine ⟨max m n, fun z hz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨F m _ (le_max_left m n) b, by rw [hψF, hb]⟩
        · obtain ⟨a, ha⟩ := hn z hz
          exact ⟨F n _ (le_max_right m n) a, by rw [hψF, ha]⟩
    choose! s hs using hn
    let K' := Subgroup.closure ((T.image s : Finset (H n)) : Set (H n))
    have hK' : K'.map (ψ n) = Subgroup.closure (T : Set (DirectLimit H F)) := by
      rw [MonoidHom.map_closure, Finset.coe_image, Set.image_image,
        Set.image_congr fun y hy => hs y hy, Set.image_id']
    obtain ⟨φ, hφ⟩ := hH n K' (Subgroup.isMulFG_iff.2 ⟨_, rfl⟩)
      fun h => hne (by rw [← hK', h, Subgroup.map_bot])
    rw [← hK']
    let e := K'.equivMapOfInjective (ψ n) (hψinj n)
    refine ⟨φ.comp e.symm.toMonoidHom, fun h => hφ (MonoidHom.ext fun a => ?_)⟩
    exact (congrArg φ (e.symm_apply_apply a)).symm.trans (DFunLike.congr_fun h (e a))
  · ext a
    have h1 := hψF n (n + 1) n.le_succ a
    rwa [hF1 n n le_rfl, hF0] at h1

/-- Every countable locally indicable group embeds in one in which all equations over it have
solutions. -/
private theorem exists_extension {G : Type} [Group G] [Countable G] (hG : IsLocallyIndicable G) :
    ∃ E : Extension G, ∀ n (v : Monoid.Coprod G (FreeGroup (Fin n))),
      (∀ a : G, ¬ IsConj v (inl a)) → ∃ x, evalAt E.φ x v = 1 := by
  have hc : ∀ n, Countable (Monoid.Coprod G (FreeGroup (Fin n))) := fun n =>
    mk_surjective.countable
  have hne : Nonempty (Σ n, Monoid.Coprod G (FreeGroup (Fin n))) := ⟨⟨0, 1⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n, Monoid.Coprod G (FreeGroup (Fin n)))
  -- solve the equations one after the other
  choose next f hf hfφ hnext using
    fun (E : Extension G) (q : Σ n, Monoid.Coprod G (FreeGroup (Fin n))) => exists_solution E q.2
  let s : ℕ → Extension G := fun n =>
    Nat.rec (motive := fun _ => Extension G) ⟨G, hG, MonoidHom.id G, injective_id⟩
      (fun n E => next E (e n)) n
  obtain ⟨L, _, _, hL, ψ, hψ, hψf, -⟩ := exists_union (fun n => (s n).H)
    (fun n => (s n).isLocallyIndicable) (fun n => f (s n) (e n)) fun n => hf (s n) (e n)
  have hφ : ∀ n, (ψ n).comp (s n).φ = (ψ 0).comp (s 0).φ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← hψf n, MonoidHom.comp_assoc]
      exact congrArg _ (hfφ (s n) (e n)).symm
  have key : ∀ q : Σ n, Monoid.Coprod G (FreeGroup (Fin n)), (∀ a : G, ¬ IsConj q.2 (inl a)) →
      ∃ x, evalAt ((ψ 0).comp (s 0).φ) x q.2 = 1 := by
    intro q hq
    obtain ⟨m, rfl⟩ := he q
    obtain ⟨x, hx⟩ := hnext (s m) (e m) hq
    refine ⟨fun j => ψ (m + 1) (x j), ?_⟩
    rw [← hφ (m + 1), ← comp_evalAt]
    exact (congrArg (ψ (m + 1)) hx).trans (map_one (ψ (m + 1)))
  exact ⟨⟨L, hL, (ψ 0).comp (s 0).φ, (hψ 0).comp (s 0).injective⟩, fun n v hv => key ⟨n, v⟩ hv⟩

private theorem isLocallyIndicable_int : IsLocallyIndicable (Multiplicative ℤ) := by
  intro H _ hne
  refine ⟨(AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)).comp H.subtype, fun h => hne ?_⟩
  refine (Subgroup.eq_bot_iff_forall H).2 fun x hx => ?_
  have h1 : ((x.toAdd : ℤ) : ℚ) = 0 := DFunLike.congr_fun h ⟨x, hx⟩
  exact Int.cast_eq_zero.1 h1

/-- A countable locally indicable group. -/
private structure CountableGroup where
  /-- The group. -/
  H : Type
  [group : Group H]
  [countable : Countable H]
  isLocallyIndicable : IsLocallyIndicable H

attribute [local instance] CountableGroup.group CountableGroup.countable

/--
Resolved true: the Kourovka Archive answers 1.2 "Yes, such groups do exist", citing Brodskiĭ
(deposited manuscript, VINITI, 1980). In the published account (Sib. Math. J. 1984) Brodskiĭ
constructs a nontrivial class of locally indicable groups in which every equation over a group of
the class has a solution in a larger group of the class, from which an affirmative answer to Bokut's
question follows (zbMATH review, Zbl 0579.20020). Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 1.2 (L. A. Bokut'); resolution: S. D. Brodskiĭ, Dep. no.
2214-80, VINITI, Moscow, 1980 (Russian); S. D. Brodskiĭ, Equations over groups, and groups with one
defining relation, Sib. Math. J. 25 (1984), 235-251 (Zbl 0579.20020), Kourovka Archive, Problem 1.2
(Yes, such groups do exist).
-/
public theorem existsAlgebraicallyClosedGroup_holds : existsAlgebraicallyClosedGroup := by
  choose next hnext using fun s : CountableGroup => exists_extension s.isLocallyIndicable
  have : Countable (Multiplicative ℤ) := .of_equiv _ Multiplicative.ofAdd
  let s : ℕ → CountableGroup := fun n =>
    Nat.rec (motive := fun _ => CountableGroup) ⟨Multiplicative ℤ, isLocallyIndicable_int⟩
      (fun _ s => ⟨(next s).H, (next s).isLocallyIndicable⟩) n
  obtain ⟨L, _, _, -, ψ, hψ, hψf, hψs⟩ := exists_union (fun n => (s n).H)
    (fun n => (s n).isLocallyIndicable) (fun n => (next (s n)).φ) fun n => (next (s n)).injective
  refine ⟨L, inferInstance, ?_, fun n v hv => ?_⟩
  · have : Nontrivial (s 0).H := inferInstanceAs (Nontrivial (Multiplicative ℤ))
    exact (hψ 0).nontrivial
  -- the equation has its coefficients in a single group of the chain
  let μ : ∀ m, Monoid.Coprod (s m).H (FreeGroup (Fin n)) →* Monoid.Coprod L (FreeGroup (Fin n)) :=
    fun m => map (ψ m) (MonoidHom.id _)
  have hμ : ∀ m m', m ≤ m' → ∀ u, ∃ u', μ m' u' = μ m u := by
    intro m m' h u
    induction h with
    | refl => exact ⟨u, rfl⟩
    | @step m' _ ih =>
      obtain ⟨u', hu'⟩ := ih
      refine ⟨map (next (s m')).φ (MonoidHom.id _) u', ?_⟩
      rw [← hu', map_map, MonoidHom.id_comp]
      exact congrArg (fun φ => map φ (MonoidHom.id (FreeGroup (Fin n))) u') (hψf m')
  obtain ⟨m, u, rfl⟩ : ∃ m u, μ m u = v := by
    clear hv
    induction v using Monoid.Coprod.induction_on with
    | inl y =>
      obtain ⟨m, a, rfl⟩ := hψs y
      exact ⟨m, inl a, map_apply_inl _ _ _⟩
    | inr u => exact ⟨0, inr u, map_apply_inr _ _ _⟩
    | mul x y hx hy =>
      obtain ⟨m₁, u₁, rfl⟩ := hx
      obtain ⟨m₂, u₂, rfl⟩ := hy
      obtain ⟨u₁', h₁⟩ := hμ m₁ _ (le_max_left m₁ m₂) u₁
      obtain ⟨u₂', h₂⟩ := hμ m₂ _ (le_max_right m₁ m₂) u₂
      exact ⟨max m₁ m₂, u₁' * u₂', by rw [map_mul, h₁, h₂]⟩
  obtain ⟨x, hx⟩ := hnext (s m) n u fun a ha => hv (ψ m a) (by
    simpa only [μ, map_apply_inl] using (μ m).map_isConj ha)
  refine ⟨fun j => ψ (m + 1) (x j), ?_⟩
  have h1 : (evalAt (MonoidHom.id L) fun j => ψ (m + 1) (x j)).comp (μ m) =
      (ψ (m + 1)).comp (evalAt (next (s m)).φ x) := by
    refine hom_ext ?_ ?_
    · ext a
      simpa [μ] using (DFunLike.congr_fun (hψf m) a).symm
    · ext j
      simp [μ]
  exact (DFunLike.congr_fun h1 u).trans
    ((congrArg (ψ (m + 1)) hx).trans (map_one (ψ (m + 1))))

end Solutions

end MathlibExt.GroupTheory.AlgebraicallyClosedGroupKourovka1Problem2Wanted
