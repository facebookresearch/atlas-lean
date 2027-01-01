/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.BurnsidePresented
public import MathlibExt.GroupTheory.UnitriangularSylow
public import Mathlib.Combinatorics.Quiver.Schreier
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! # The cube-subgroup cover of the two-loop rose

The generators act by left multiplication on unitriangular matrices over the field of
three elements. The important direction of the kernel calculation is that killing
all cubes imposes enough relations to collect every word into three coordinates.
-/

public section
open Matrix Function Set Quiver
open scoped MatrixGroups
open MathlibExt.GroupTheory.BurnsideHigmanEmbeddingKourovka12Problem32Wanted
namespace CubeRose

local notation "K" => ZMod 3
local notation "B" => BurnsidePresented 3 2 ∅
private abbrev rels : Set (FreeGroup (Fin 2)) :=
  (↑(∅ : Finset (FreeGroup (Fin 2))) : Set _) ∪ Set.range fun w => w ^ 3

private def mat (x y z : K) : SL(3, K) := ⟨!![1, x, z; 0, 1, y; 0, 0, 1], by
  simp [Matrix.det_fin_three]⟩

private theorem mat_mul (x y z u v w : K) : mat x y z * mat u v w =
    mat (x + u) (y + v) (z + w + x * v) := by
  apply Subtype.ext; change (mat x y z).val * (mat u v w).val = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem mat_zero : mat 0 0 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl

/- The concrete Heisenberg group, as a subgroup of the native special linear group. -/
abbrev unitriangular : Subgroup SL(3, K) :=
  (Matrix.GeneralLinearGroup.upperUnitriangular 3 3).comap Matrix.SpecialLinearGroup.toGL

private lemma mem_unitriangular (g : SL(3, K)) :
    g ∈ unitriangular ↔ ∃ x y z, g = mat x y z := by
  rw [unitriangular, Subgroup.mem_comap, Matrix.GeneralLinearGroup.mem_upperUnitriangular]
  change (g.val.IsUpperTriangular ∧ ∀ i, g.val i i = 1) ↔ _
  constructor
  · rintro ⟨up, diag⟩
    refine ⟨g 0 1, g 1 2, g 0 2, ?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact diag _ | exact up (by decide)
  · rintro ⟨x, y, z, rfl⟩
    constructor
    · intro i j h
      change j < i at h
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
    · intro i; fin_cases i <;> rfl

def sheet (x y z : K) : unitriangular :=
  ⟨mat x y z, (mem_unitriangular _).mpr ⟨x, y, z, rfl⟩⟩

private lemma sheet_mul (x y z u v w : K) : sheet x y z * sheet u v w =
    sheet (x + u) (y + v) (z + w + x * v) := Subtype.ext (mat_mul ..)
private lemma sheet_zero : sheet 0 0 0 = 1 := Subtype.ext mat_zero

/-- **Three coordinates label the twenty-seven sheets of the cube cover.**
The entries in positions $(1,2),(2,3),(1,3)$ of an upper unitriangular three-by-three
matrix over $\mathbb F_3$ independently label a sheet. The identity has label $(0,0,0)$.

Source: The cover and its sheet count are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 13, p. 80. The matrix coordinates are derived here. -/
def coordinates : unitriangular ≃ K × K × K where
  toFun g := (g.val 0 1, g.val 1 2, g.val 0 2)
  invFun t := sheet t.1 t.2.1 t.2.2
  left_inv := by
    rintro ⟨g, hg⟩
    obtain ⟨x, y, z, rfl⟩ := (mem_unitriangular g).mp hg
    rfl
  right_inv t := rfl

@[simp] theorem coordinates_sheet (x y z : K) : coordinates (sheet x y z) = (x, y, z) := by rfl

def step (i : Fin 2) : unitriangular := ![sheet 1 0 0, sheet 0 1 0] i

private lemma cube (g : unitriangular) : g ^ 3 = 1 := by
  obtain ⟨⟨x, y, z⟩, rfl⟩ := coordinates.symm.surjective g
  change sheet x y z ^ 3 = 1
  rw [pow_succ, pow_two, sheet_mul, sheet_mul, ← sheet_zero]
  congr 1 <;> ring_nf <;> simp [show (3 : K) = 0 by decide]

private def eval : B →* unitriangular := PresentedGroup.toGroup (f := step) (by
  rintro r (h | ⟨w, rfl⟩); · exact (Finset.notMem_empty _ h).elim
  rw [map_pow, cube])

private lemma exponent (g : B) : g ^ 3 = 1 := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels g
  rw [← map_pow]; exact PresentedGroup.one_of_mem (Or.inr ⟨w, rfl⟩)

private lemma commutes_conjugate {G : Type*} [Group G] (h : ∀ g : G, g ^ 3 = 1) (u v : G) :
    Commute u (v * u * v⁻¹) := by
  let w := v * v * u * (v * v)⁻¹
  have prod (a : G) : a * (v * a * v⁻¹) * (v * v * a * (v * v)⁻¹) = 1 := by
    calc
      _ = (a * v) ^ 3 * (v ^ 3)⁻¹ := by simp only [pow_succ, pow_zero]; group
      _ = 1 := by rw [h, h]; simp
  have e : u * (v * u * v⁻¹) * w = 1 := prod u
  have e' : w * (v * u * v⁻¹) * u = 1 := by
    have t := congrArg Inv.inv (prod u⁻¹)
    simpa [w, mul_assoc] using t
  change u * (v * u * v⁻¹) = (v * u * v⁻¹) * u
  exact (eq_inv_of_mul_eq_one_left e).trans
    (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using e')).symm

private def a : B := PresentedGroup.of (rels := rels) 0
private def b : B := PresentedGroup.of (rels := rels) 1
private def c : B := a * b * a⁻¹ * b⁻¹

private theorem ca : Commute c a := by
  have h := (commutes_conjugate exponent a b).inv_right
  change (a * b * a⁻¹ * b⁻¹) * a = a * (a * b * a⁻¹ * b⁻¹)
  calc
    _ = a * ((b * a * b⁻¹)⁻¹ * a) := by group
    _ = a * (a * (b * a * b⁻¹)⁻¹) := by rw [h.eq]
    _ = _ := by group

private theorem cb : Commute c b := by
  have h := commutes_conjugate exponent b a
  change (a * b * a⁻¹ * b⁻¹) * b = b * (a * b * a⁻¹ * b⁻¹)
  calc
    _ = a * b * a⁻¹ := by group
    _ = (b * (a * b * a⁻¹)) * b⁻¹ := by rw [h.eq]; group
    _ = _ := by group

private theorem collect (i : ℕ) : a ^ i * b = b * a ^ i * c ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ = a * (a ^ i * b) := by rw [pow_succ']; group
      _ = a * b * a ^ i * c ^ i := by rw [ih]; group
      _ = b * a * c * a ^ i * c ^ i := by
        rw [show b * a * c = a * b by
          rw [mul_assoc, ← ca.eq, ← mul_assoc, ← cb.eq]; unfold c; group]
      _ = _ := by rw [mul_assoc (b * a) c, (ca.pow_right i).eq]; group

private lemma normal (g : B) : ∃ i j k : ℕ, g = b ^ j * a ^ i * c ^ k := by
  -- Collect by right multiplication; inverse generators are squares in this quotient.
  let P (g : B) := ∃ i j k : ℕ, g = b ^ j * a ^ i * c ^ k
  have next (g : B) (u : Fin 2) (hg : P g) : P (g * PresentedGroup.of (rels := rels) u) := by
    obtain ⟨i, j, k, rfl⟩ := hg
    fin_cases u
    · refine ⟨i + 1, j, k,?_⟩; change _ * a = _
      rw [mul_assoc _ (c ^ k) a, (ca.pow_left k).eq]; group
    · refine ⟨i, j + 1, k + i,?_⟩; change _ * b = _
      rw [mul_assoc _ (c ^ k) b, (cb.pow_left k).eq, ← mul_assoc _ b _,
        mul_assoc (b ^ j) _ b, collect]; group
  have mem : g ∈ Subgroup.closure (range (PresentedGroup.of (rels := rels))) := by simp
  apply Subgroup.closure_induction_right (p := fun t _ ↦ P t) ?_ ?_ ?_ mem
  · exact ⟨0, 0, 0, by simp⟩
  · rintro x _ _ ⟨u, rfl⟩ hx; exact next x u hx
  · rintro x _ _ ⟨u, rfl⟩ hx
    let t := PresentedGroup.of (rels := rels) u
    have h2 : t * t = t⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using exponent t)
    change P (x * t⁻¹); rw [← h2, ← mul_assoc]; exact next _ u (next x u hx)

private theorem eval_a : eval a = sheet 1 0 0 := PresentedGroup.toGroup.of ..
private theorem eval_b : eval b = sheet 0 1 0 := PresentedGroup.toGroup.of ..
private theorem eval_c : eval c = sheet 0 0 1 := by
  have h : c * b * a = a * b := by unfold c; group
  have e := congrArg eval h
  simp only [map_mul, eval_a, eval_b] at e
  apply mul_right_cancel (b := sheet 0 1 0)
  apply mul_right_cancel (b := sheet 1 0 0)
  rw [e]; simp [sheet_mul]

private lemma eval_normal (i j k : ℕ) :
    eval (b ^ j * a ^ i * c ^ k) = sheet (i : K) (j : K) (k : K) := by
  have ha (u : ℕ) : sheet 1 0 0 ^ u = sheet u 0 0 := by
    induction u with
    | zero => simp [sheet_zero]
    | succ u ih => rw [pow_succ, ih, sheet_mul]; simp
  have hb (u : ℕ) : sheet 0 1 0 ^ u = sheet 0 u 0 := by
    induction u with
    | zero => simp [sheet_zero]
    | succ u ih => rw [pow_succ, ih, sheet_mul]; simp
  have hc (u : ℕ) : sheet 0 0 1 ^ u = sheet 0 0 u := by
    induction u with
    | zero => simp [sheet_zero]
    | succ u ih => rw [pow_succ, ih, sheet_mul]; simp
  simp [map_mul, map_pow, eval_a, eval_b, eval_c, ha, hb, hc, sheet_mul]

/-- **The rank-two exponent-three Burnside quotient is the mod-three Heisenberg group.**
The two marked free generators go to the elementary unitriangular matrices in positions
$(1,2)$ and $(2,3)$. Killing cubes of all words makes their commutator central. Each
class has a unique normal form $b^j a^i [a,b]^k$ with all three exponents modulo three.

Source: Derived to determine the cover posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 13, p. 80. The exercise specifies 27 sheets, not this matrix model. -/
noncomputable def burnside : B ≃* unitriangular := by
  let decode (g : unitriangular) := b ^ (coordinates g).2.1.val * a ^ (coordinates g).1.val *
    c ^ (coordinates g).2.2.val
  refine MulEquiv.ofBijective eval ⟨LeftInverse.injective (g := decode) ?_, ?_⟩
  · intro g; obtain ⟨i, j, k, rfl⟩ := normal g
    have red (x : B) (n : ℕ) : x ^ (n : K).val = x ^ n := by
      rw [ZMod.val_natCast]; exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) (exponent x)
    simp only [decode, eval_normal]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (red b j) (red a i)) (red c k)
  · intro g; obtain ⟨⟨x, y, z⟩, rfl⟩ := coordinates.symm.surjective g
    refine ⟨b ^ y.val * a ^ x.val * c ^ z.val, ?_⟩
    change eval _ = sheet x y z; rw [eval_normal]; simp

@[simp] theorem burnside_of (i : Fin 2) : burnside (PresentedGroup.of i) = step i := by
  change eval (PresentedGroup.of (rels := rels) i) = step i
  exact PresentedGroup.toGroup.of ..

private lemma cube_closure {G : Type*} [Group G] :
    Subgroup.normalClosure (range fun w : G ↦ w ^ 3) =
      Subgroup.closure (range fun w : G ↦ w ^ 3) := by
  refine le_antisymm ?_ Subgroup.closure_le_normalClosure
  rw [Subgroup.normalClosure, Subgroup.closure_le]; intro g hg
  obtain ⟨_, ⟨w, rfl⟩, h⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain ⟨v, rfl⟩ := isConj_iff.mp h
  exact Subgroup.subset_closure ⟨v * w * v⁻¹, conj_pow⟩

/- The set of cubes is already conjugation-invariant. -/
theorem kernel : (FreeGroup.lift step).ker =
    Subgroup.closure (range fun w : FreeGroup (Fin 2) ↦ w ^ 3) := by
  have fact : FreeGroup.lift step = burnside.toMonoidHom.comp (PresentedGroup.mk rels) := by
    apply FreeGroup.ext_hom; intro i; simp [PresentedGroup.of, ← burnside_of]
  ext w; rw [MonoidHom.mem_ker, fact, MonoidHom.comp_apply]
  change burnside _ = 1 ↔ _
  rw [burnside.map_eq_one_iff, PresentedGroup.mk_eq_one_iff]; simp [rels, cube_closure]

/-- **The signed words that close upstairs are precisely the cube subgroup.**
Lift a signed word in the two oriented petals from any sheet of the rose cover.
It ends where it started exactly when its free-group element belongs to the normal
subgroup generated by the cubes of all words, not just the cubes of the two letters.
The endpoint uses Mathlib's left Schreier action (the last letter acts first).

Source: The covering subgroup is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 13, p. 80. The test in matrix coordinates is derived here. -/
theorem closed_iff (g : SchreierGraph unitriangular step) (w : List (Fin 2 × Bool)) :
    SchreierGraph.evalWord step w • g = g ↔ FreeGroup.mk w ∈
      Subgroup.closure (Set.range fun u : FreeGroup (Fin 2) ↦ u ^ 3) := by
  rw [← kernel, MonoidHom.mem_ker]
  let x := FreeGroup.lift step (FreeGroup.mk w)
  change SchreierGraph.ofVertex (x * g.toVertex) = g ↔ x = 1
  constructor
  · intro h; exact mul_right_cancel (show x * g.toVertex = 1 * g.toVertex by
      simpa using congrArg SchreierGraph.toVertex h)
  · intro h; rw [h, one_mul]

theorem sheet_count : Nat.card unitriangular = 27 := by
  rw [Nat.card_congr coordinates, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

theorem cube_index : (Subgroup.closure (range fun w : FreeGroup (Fin 2) ↦ w ^ 3)).index = 27 := by
  rw [← cube_closure, Subgroup.index_eq_card]
  have h : Nat.card B = 27 := (Nat.card_congr burnside.toEquiv).trans sheet_count
  simpa only [BurnsidePresented, Finset.coe_empty, Set.empty_union, PresentedGroup] using h

/-- **The cube-subgroup covering of the two-loop rose is connected and has 27 sheets.**
Use the label projection from the Schreier quiver of the two marked elementary matrices
to the one-vertex quiver with two loops. At every vertex the projection is bijective on
outgoing and incoming stars. All 27 vertices are reachable by signed lifts.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 13, p. 80. This is the labeled graph model. -/
theorem cover : (SchreierGraph.labelling unitriangular step).IsCovering ∧
    Nat.card (SchreierGraph unitriangular step) = 27 ∧ ∀ x y : SchreierGraph unitriangular step,
    Quiver.Reachable (Symmetrify.of.obj x) (Symmetrify.of.obj y) := by
  refine ⟨SchreierGraph.labelling_isCovering _, ?_, ?_⟩
  · exact (Nat.card_congr (SchreierGraph.equiv unitriangular step).symm).trans sheet_count
  · intro x y; apply (SchreierGraph.reachable_iff step x y).mpr
    let g := y.toVertex * x.toVertex⁻¹
    have gen : Subgroup.closure (range step) = ⊤ := by
      have h := congrArg (Subgroup.map burnside.toMonoidHom) (PresentedGroup.closure_range_of rels)
      rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top] at h
      have hr : burnside.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr burnside.surjective
      rw [hr] at h
      simpa only [Function.comp_def, MulEquiv.coe_toMonoidHom, burnside_of] using h
    refine ⟨g, gen ▸ Subgroup.mem_top _, SchreierGraph.ext ?_⟩
    change y.toVertex * x.toVertex⁻¹ * x.toVertex = _; group

private def advance (i : Fin 2) (v : K × K × K) : K × K × K :=
  if i = 0 then (1 + v.1, v.2.1, v.2.2 + v.2.1) else (v.1, 1 + v.2.1, v.2.2)

theorem marked_steps (x y z : K) :
    step 0 * sheet x y z = sheet (x + 1) y (z + y) ∧
    step 1 * sheet x y z = sheet x (y + 1) z := by
  constructor <;> simp [step, sheet_mul, add_comm]

private theorem moved (i : Fin 2) (g : unitriangular) :
    coordinates (step i * g) = advance i (coordinates g) := by
  obtain ⟨⟨x, y, z⟩, rfl⟩ := coordinates.symm.surjective g
  change coordinates (step i * sheet x y z) = advance i (x, y, z)
  fin_cases i
  · change coordinates (step 0 * sheet x y z) = advance 0 (x, y, z)
    erw [(marked_steps x y z).1]; simp [coordinates, advance, sheet, mat, add_comm]
  · change coordinates (step 1 * sheet x y z) = advance 1 (x, y, z)
    erw [(marked_steps x y z).2]; simp [coordinates, advance, sheet, mat, add_comm]

private def triData (i : Fin 2) (uv : K × K) (t : K) : K × K × K :=
  if i = 0 then (t, uv.1, uv.2 + t * uv.1) else (uv.1, t, uv.2)

def triangle (i : Fin 2) (uv : K × K) (t : K) : unitriangular :=
  coordinates.symm (triData i uv t)

/-- **Each petal lifts to nine disjoint oriented triangles.**
For either petal, the triangles have two independent mod-three labels. Their vertices
with a choice of position give every sheet exactly once, and advancing the position
by one traverses the outgoing edge labeled by that petal. Thus the circuits read
$aaa$ or $bbb$ and have three distinct vertices.

Source: The labeled triangles are specified in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 13, p. 80. The marked lists are derived here. -/
theorem triangles (i : Fin 2) :
    Bijective (fun t : (K × K) × K ↦ triangle i t.1 t.2) ∧
    ∀ uv t, step i * triangle i uv t = triangle i uv (t + 1) := by
  have h : ∀ j : Fin 2, Bijective (fun t : (K × K) × K ↦ triData j t.1 t.2) := by decide
  refine ⟨coordinates.symm.bijective.comp (h i), ?_⟩
  intro uv t; apply coordinates.injective; rw [moved]; simp only [triangle, Equiv.apply_symm_apply]
  exact (by decide : ∀ (i : Fin 2) (uv : K × K) (t : K), advance i (triData i uv t) =
    triData i uv (t + 1)) i uv t

private def hexData (u v : K) : Fin 6 → K × K × K :=
  ![(0, u, v), (1, u, v + u), (1, u + 1, v + u), (2, u + 1, v + 2 * u + 1),
    (2, u + 2, v + 2 * u + 1), (0, u + 2, v)]

def hexagon (uv : K × K) (i : Fin 6) : unitriangular := coordinates.symm (hexData uv.1 uv.2 i)

private def color (i : Fin 6) : Fin 2 := Fin.ofNat 2 i.val

/-- **Nine alternating hexagons use every marked oriented edge of the cube cover once.**
From any of nine starts $(0,u,v)$ take alternately the $a$-edge and the $b$-edge.
The resulting six vertices are distinct and the next step returns to the start. The
map sending a hexagon with a marked side to its source sheet and outgoing petal label
is bijective. These are incidence statements for the labeled graph, not a conclusion
about the homeomorphism type of a surface based just on its Euler characteristic.

Source: The hexagons are specified in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 13, p. 80. The explicit circuits and dart bijection are derived here. -/
theorem hexagons : (∀ (uv : K × K) (i : Fin 6), step (Fin.ofNat 2 i.val) * hexagon uv i =
      hexagon uv (i + 1)) ∧ (∀ uv, Injective (hexagon uv)) ∧
    Bijective (fun t : (K × K) × Fin 6 ↦ (hexagon t.1 t.2, Fin.ofNat 2 t.2.val)) := by
  constructor
  · intro uv i; apply coordinates.injective; rw [moved]
    simp only [hexagon, Equiv.apply_symm_apply]
    exact (by decide : ∀ (uv : K × K) (i : Fin 6), advance (color i) (hexData uv.1 uv.2 i) =
      hexData uv.1 uv.2 (i + 1)) uv i
  constructor
  · intro uv; exact coordinates.symm.injective.comp
      ((by decide : ∀ u v : K, Injective (hexData u v)) uv.1 uv.2)
  · let d := coordinates.symm.prodCongr (Equiv.refl (Fin 2))
    exact d.bijective.comp (by decide : Bijective (fun t : (K × K) × Fin 6 ↦
      (hexData t.1.1 t.1.2 t.2, color t.2)))


/- Around each vertex, in cyclic order: +a, -b, +b, -a. -/
def turn (l : Fin 2 × Bool) : Fin 2 × Bool :=
  if l.2 then (1 - l.1, false) else (l.1, true)

/- Follow the given directed side and turn from its reversed label. -/
def faceNext (d : unitriangular × Fin 2 × Bool) : unitriangular × Fin 2 × Bool :=
  ((if d.2.2 then step d.2.1 else (step d.2.1)⁻¹) * d.1, turn (d.2.1, !d.2.2))

/-- **One cyclic ordering of the four rose germs gives the triangles and alternating hexagons.**
Take the cyclic order $+a,-b,+b,-a$ at every sheet. Following a side and turning from
its reverse traverses each triangle in the positive direction and each hexagon in the
opposite direction. Each negatively oriented dart occurs exactly once in the marked
hexagons, and the positive darts are exactly those enumerated by the triangles.

Source: The face labels and counts are specified in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §1.3, Exercise 13, p. 80. This rotation certificate is derived here. -/
theorem facial_walks :
    (∀ l, turn^[4] l = l ∧ Injective (fun i : Fin 4 ↦ turn^[i.val] l)) ∧
    (∀ i uv t, faceNext (triangle i uv t, i, true) = (triangle i uv (t + 1), i, true)) ∧
    (∀ uv (j : Fin 6), faceNext (hexagon uv (j + 1), Fin.ofNat 2 j.val, false) =
      (hexagon uv j, Fin.ofNat 2 (j - 1).val, false)) ∧
    Bijective (fun t : (K × K) × Fin 6 ↦ (hexagon t.1 (t.2 + 1), Fin.ofNat 2 t.2.val)) := by
  refine ⟨by decide, fun i uv t ↦ ?_, fun uv j ↦ ?_, ?_⟩
  · simp [faceNext, turn, (triangles i).2 uv t]
  · have back : (step (color j))⁻¹ * hexagon uv (j + 1) = hexagon uv j :=
      inv_mul_eq_iff_eq_mul.mpr (hexagons.1 uv j).symm
    have hturn : turn (color j, true) = (color (j - 1), false) :=
      (by decide : ∀ k : Fin 6, turn (color k, true) = (color (k - 1), false)) j
    exact Prod.ext back hturn
  · let move : (unitriangular × Fin 2) ≃ (unitriangular × Fin 2) := {
      toFun t := (step t.2 * t.1, t.2)
      invFun t := ((step t.2)⁻¹ * t.1, t.2)
      left_inv t := by simp
      right_inv t := by simp }
    convert move.bijective.comp hexagons.2.2 using 1
    funext t; exact Prod.ext (hexagons.1 t.1 t.2).symm rfl

end CubeRose
