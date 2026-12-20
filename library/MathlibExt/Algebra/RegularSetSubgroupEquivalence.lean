/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Regular subsets of `GL(V) ∪ {0}` and subgroups (Kourovka Notebook Problem 10.48)

Kourovka Notebook, Archive of Solved Problems, Problem 10.48 (N. D. Podufalov): `R ⊆ GL(V) ∪ {0}`,
for `V` finite-dimensional over a field of prime order, is regular if `|R| = |V|`, `0, 1 ∈ R` and
`vx ≠ vy` for every non-trivial `v ∈ V` and distinct `x, y ∈ R`. The maps `τ : x ↦ x⁻¹` (`0 ↦ 0`),
`ε : x ↦ 1 - x` and `μ_g : x ↦ x g⁻¹` (`g` a non-zero element of the set) preserve regularity, and
two regular sets are equivalent if one is obtained from the other by a sequence of them. (a) Study
the equivalence classes. (b) Is every regular subset equivalent to a subgroup of `GL(V)` together
with `0`?

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.48 (N. D.
Podufalov). UnsolvedMath record UM-00700663 (`KOU-10.48`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`V = (ZMod p)^m` with matrices acting on row vectors (`Matrix.vecMul`). Part (a) asks for a study,
not a proposition, and is not formalized. Equivalence is reachability by finitely many steps
(`Relation.ReflTransGen`); each step can be undone (`τ` and `ε` are involutions, and `μ_{g⁻¹}`
undoes `μ_g`, as `g⁻¹ = 1 · g⁻¹` lies in the transformed set).

The counterexample is the Hall regular set over `ZMod 5`. Two finite matrix charts suffice
up to translation and invertible left and right multiplication. Their centered charts fail
closure under the ternary product `x * y⁻¹ * z`, unlike a subgroup together with zero.
-/

@[expose] public section

namespace MathlibExt.Algebra.RegularSetSubgroupEquivalenceKourovka10Problem48Wanted

/-- A regular subset of `GL(V) ∪ {0}` for `V = (ZMod p)^m` (matrices acting on row vectors):
`R.ncard = p ^ m` (natural-number cardinality, an infinite set counting as `0`; for prime `p` the
set `R` is finite and this says `|R| = |V|`), `0, 1 ∈ R`, every nonzero element of `R` is
invertible, and `v x ≠ v y` for every nonzero `v ∈ V` and distinct `x, y ∈ R`. Kourovka 10.48
concerns prime `p`. -/
def IsRegularSet (p m : ℕ) (R : Set (Matrix (Fin m) (Fin m) (ZMod p))) : Prop :=
  R.ncard = p ^ m ∧ 0 ∈ R ∧ 1 ∈ R ∧ (∀ x ∈ R, x ≠ 0 → IsUnit x) ∧
    ∀ v : Fin m → ZMod p, v ≠ 0 → ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Matrix.vecMul v x ≠ Matrix.vecMul v y

/-- One transformation step on subsets of matrices: `τ : x ↦ x⁻¹` (with `0 ↦ 0`), `ε : x ↦ 1 - x`,
or `μ_g : x ↦ x g⁻¹` for a nonzero element `g` of the set being transformed. -/
def RegularStep {p m : ℕ} (R R' : Set (Matrix (Fin m) (Fin m) (ZMod p))) : Prop :=
  R' = (fun x => x⁻¹) '' R ∨ R' = (fun x => 1 - x) '' R ∨
    ∃ g ∈ R, g ≠ 0 ∧ R' = (fun x => x * g⁻¹) '' R

/-- Kourovka 10.48(b) (N. D. Podufalov): every regular subset is equivalent, by a finite sequence of
the transformations `τ`, `ε`, `μ_g`, to `G ∪ {0}` for a subgroup `G` of `GL(V)`. -/
def regularSetEquivalentToSubgroup : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (m : ℕ) (R : Set (Matrix (Fin m) (Fin m) (ZMod p))), IsRegularSet p m R →
    ∃ G : Subgroup (GL (Fin m) (ZMod p)),
      Relation.ReflTransGen RegularStep R ((fun g : GL (Fin m) (ZMod p) => (g : Matrix _ _ _)) ''
        (G : Set (GL (Fin m) (ZMod p))) ∪ {0})

private abbrev F := ZMod 5
private abbrev M := Matrix (Fin 2) (Fin 2) F
private abbrev Q := F × F × F × F
private abbrev I := Fin 25

-- Small certificates use the four entries as base-five digits in row-major order.
private def unpack (n : ℕ) : Q := (↑(n / 125), ↑(n / 25), ↑(n / 5), ↑n)
private def key (x : Q) : I := ⟨(5 * x.1.val + x.2.1.val) % 25, Nat.mod_lt _ (by decide)⟩
private def mat (x : Q) : M := !![x.1, x.2.1; x.2.2.1, x.2.2.2]
private def plus (x y : Q) : Q :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
private def minus (x y : Q) : Q :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)
private def times (x y : Q) : Q :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)
private def rev (x : Q) : Q :=
  let t := (x.1 * x.2.2.2 - x.2.1 * x.2.2.1) ^ 3
  (t * x.2.2.2, -(t * x.2.1), -(t * x.2.2.1), t * x.1)
private abbrev qOne : Q := (1, 0, 0, 1)
private abbrev qZero : Q := (0, 0, 0, 0)

private theorem mat_inj : Function.Injective mat := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ w
  have h₀₀ : a = e := congrArg (fun z : M => z 0 0) w
  have h₀₁ : b = f := congrArg (fun z : M => z 0 1) w
  have h₁₀ : c = g := congrArg (fun z : M => z 1 0) w
  have h₁₁ : d = h := congrArg (fun z : M => z 1 1) w
  simp [h₀₀, h₀₁, h₁₀, h₁₁]

private theorem mat_mul (x y : Q) : mat (times x y) = mat x * mat y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, times, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat_sub (x y : Q) : mat (minus x y) = mat x - mat y := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem mat_zero : mat qZero = 0 := by decide
private theorem mat_one : mat qOne = 1 := by decide
private def Good (x : Q) : Prop := times x (rev x) = qOne ∧ times (rev x) x = qOne
private instance (x : Q) : Decidable (Good x) := inferInstanceAs (Decidable (_ ∧ _))
private def asUnit (x : Q) (h : Good x) : Mˣ :=
  ⟨mat x, mat (rev x), by rw [← mat_mul, h.1, mat_one], by rw [← mat_mul, h.2, mat_one]⟩

-- The first chart is the Hall set: scalar matrices and the matrices with square 2 and trace 0.
-- The second is the inverse of the first after translation by its entry with first row (0,1).
-- In both, the first row indexes the entries, in lexicographic order.
private def chart (i : Bool) (k : I) : Q := unpack <| (if i then
  #[0, 35, 70, 90, 105, 149, 164, 179, 206, 241, 273, 288, 303, 343, 358, 397, 412, 427, 467,
    482, 521, 536, 551, 584, 619]
  else #[0, 35, 55, 95, 115, 126, 159, 194, 214, 249, 252, 293, 323, 333, 363, 378, 417, 447, 457,
    487, 504, 531, 566, 586, 621])[k.val]!
private def delta (i : Bool) (a k : I) : Q := minus (chart i k) (chart i a)

private theorem delta_self (i : Bool) (a : I) : delta i a a = qZero := by
  simp [delta, minus, qZero]

set_option maxRecDepth 8192 in
private theorem differences : ∀ (i : Bool) (a k : I), k ≠ a → Good (delta i a k) := by decide

-- For each choice of chart and origin, inversion gives a two-sided linear image of a
-- translated chart. Each row records (destination chart, origin, left and right multipliers).
private abbrev Route := Bool × I × ℕ × ℕ
private def route (i : Bool) (a : I) : Route := (if i then
  #[(false, 1, 126, 126), (true, 1, 126, 378), (false, 1, 126, 504), (true, 3, 35, 80),
    (true, 3, 126, 126), (true, 5, 126, 126), (true, 6, 224, 596), (true, 5, 35, 367),
    (false, 1, 35, 493), (false, 1, 35, 413), (true, 3, 126, 448), (true, 5, 126, 458),
    (true, 3, 126, 322), (true, 6, 40, 556), (true, 6, 40, 184), (true, 3, 40, 293),
    (true, 5, 40, 417), (true, 3, 40, 363), (true, 6, 126, 241), (true, 6, 126, 161),
    (true, 5, 40, 55), (true, 6, 206, 206), (true, 5, 40, 487), (false, 1, 40, 363),
    (false, 1, 40, 293)]
  else #[(false, 0, 30, 90), (true, 0, 126, 126), (true, 0, 127, 502), (true, 0, 30, 120),
    (true, 0, 35, 70), (false, 5, 41, 345), (true, 0, 39, 455), (true, 0, 165, 58),
    (true, 0, 183, 471), (true, 0, 41, 430), (false, 10, 34, 465), (true, 0, 154, 154),
    (true, 0, 49, 170), (true, 0, 31, 245), (true, 0, 217, 158), (false, 10, 46, 335),
    (true, 0, 151, 529), (true, 0, 31, 530), (true, 0, 49, 605), (true, 0, 213, 548),
    (false, 5, 39, 455), (true, 0, 41, 345), (true, 0, 160, 73), (true, 0, 197, 331),
    (true, 0, 39, 320)])[a.val]!
private def left (t : Route) : Q := unpack t.2.2.1
private def right (t : Route) : Q := unpack t.2.2.2
private def dest (t : Route) (k : I) : Q := times (times (left t) (delta t.1 t.2.1 k)) (right t)
private def fwd (i : Bool) (a k : I) : I :=
  let t := route i a
  key (plus (times (times (rev (left t)) (rev (delta i a k))) (rev (right t))) (chart t.1 t.2.1))
private def back (i : Bool) (a k : I) : I := key (plus (rev (dest (route i a) k)) (chart i a))

private theorem route_units : ∀ (i : Bool) (a : I),
    Good (left (route i a)) ∧ Good (right (route i a)) := by decide
set_option maxRecDepth 8192 in
private theorem route_fwd : ∀ (i : Bool) (a k : I),
    rev (delta i a k) = dest (route i a) (fwd i a k) := by decide
set_option maxRecDepth 8192 in
private theorem route_back : ∀ (i : Bool) (a k : I),
    rev (delta i a (back i a k)) = dest (route i a) k := by decide

-- In each centered chart some ternary product x * y⁻¹ * z is missing. Recording witnesses
-- avoids enumerating triples in the kernel. This obstruction is unchanged by two-sided scaling.
private def witness (i : Bool) (a : I) : I × I × I := (if i then
  #[(1, 2, 1), (0, 3, 5), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0),
    (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0),
    (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0),
    (0, 1, 0)]
  else #[(1, 2, 5), (0, 2, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 2),
    (0, 1, 0), (0, 1, 2), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 2), (0, 1, 0), (0, 1, 0),
    (0, 1, 0), (0, 1, 0), (0, 1, 2), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 2), (0, 1, 0),
    (0, 1, 2)])[a.val]!
private def triple (i : Bool) (a : I) : Q :=
  let w := witness i a
  times (times (delta i a w.1) (rev (delta i a w.2.1))) (delta i a w.2.2)
set_option maxRecDepth 8192 in
private theorem missing : ∀ (i : Bool) (a k : I), triple i a ≠ delta i a k := by decide

private def act (u v : Mˣ) (x : M) : M := ↑u * x * ↑v
private def frame (i : Bool) (a : I) (u v : Mˣ) : Set M :=
  Set.range fun k => act u v (mat (delta i a k))
private def Covered (R : Set M) : Prop := ∃ i a u v, R = frame i a u v ∧ (1 : M) ∈ R

private theorem act_inj (u v : Mˣ) : Function.Injective (act u v) := by
  intro x y h
  simpa [act, mul_assoc] using congrArg (act u⁻¹ v⁻¹) h

private theorem inv_unit (u : Mˣ) : (↑u : M)⁻¹ = ↑(u⁻¹) := Matrix.inv_eq_right_inv u.mul_inv

private theorem inv_act (i : Bool) (a k : I) (u v : Mˣ) :
    (act u v (mat (delta i a k)))⁻¹ = act v⁻¹ u⁻¹ (mat (rev (delta i a k))) := by
  by_cases h : k = a
  · subst k
    rw [delta_self, show rev qZero = qZero by decide, mat_zero]
    simp [act]
  · let w := asUnit _ (differences i a k h)
    calc
      _ = (↑(u * w * v) : M)⁻¹ := rfl
      _ = ↑((u * w * v)⁻¹) := inv_unit _
      _ = _ := by simp [mul_assoc, act, w, asUnit]

private theorem frame_zero (i : Bool) (a : I) (u v : Mˣ) : (0 : M) ∈ frame i a u v :=
  ⟨a, by simp [act, delta_self, mat_zero]⟩

private theorem inverted (i : Bool) (a : I) (u v : Mˣ) :
    ∃ j b l r, (fun x : M => x⁻¹) '' frame i a u v = frame j b l r := by
  let t := route i a
  let l := asUnit (left t) (route_units i a).1
  let r := asUnit (right t) (route_units i a).2
  refine ⟨t.1, t.2.1, v⁻¹ * l, r * u⁻¹, ?_⟩
  have image_eq (k : I) :
      act v⁻¹ u⁻¹ (mat (dest t k)) = act (v⁻¹ * l) (r * u⁻¹) (mat (delta t.1 t.2.1 k)) := by
    simp [dest, act, mat_mul, l, r, asUnit, mul_assoc]
  ext x
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨fwd i a k, ?_⟩
    change _ = (act u v (mat (delta i a k)))⁻¹
    rw [inv_act, route_fwd i a k]
    exact (image_eq _).symm
  · rintro ⟨k, rfl⟩
    refine ⟨_, ⟨back i a k, rfl⟩, ?_⟩
    change (act u v (mat (delta i a (back i a k))))⁻¹ = _
    rw [inv_act, route_back]
    exact image_eq _

private theorem recenter (u v : Mˣ) (A C X : M) :
    act u v (C - A) - act u v (X - A) = act (-u) v (X - C) := by
  have h : C - A - (X - A) = -(X - C) := by abel
  calc
    _ = ↑u * (C - A - (X - A)) * ↑v := by simp only [act, mul_sub, sub_mul]
    _ = _ := by
      rw [h]
      change (↑u * -(X - C)) * ↑v = (-(↑u : M) * (X - C)) * ↑v
      simp only [mul_neg, neg_mul]

private theorem step_covered {R R' : Set M} (hR : Covered R) (h : RegularStep R R') :
    Covered R' := by
  obtain ⟨i, a, u, v, rfl, h₁⟩ := hR
  rcases h with rfl | rfl | ⟨g, ⟨k, rfl⟩, hk, rfl⟩
  · obtain ⟨j, b, l, r, he⟩ := inverted i a u v
    exact ⟨j, b, l, r, he, 1, h₁, by simp⟩
  · obtain ⟨c, hc⟩ := h₁
    change act u v (mat (delta i a c)) = 1 at hc
    have he (k : I) : 1 - act u v (mat (delta i a k)) = act (-u) v (mat (delta i c k)) := by
      rw [← hc]
      simpa only [delta, mat_sub] using
        recenter u v (mat (chart i a)) (mat (chart i c)) (mat (chart i k))
    refine ⟨i, c, -u, v, ?_, 0, frame_zero .., by simp⟩
    ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (he k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, he k⟩
  · have hka : k ≠ a := by
      rintro rfl
      exact hk (by simp [act, delta_self, mat_zero])
    let w := u * asUnit _ (differences i a k hka) * v
    have hgw : act u v (mat (delta i a k)) = (↑w : M) := rfl
    change Covered ((fun x : M => x * (act u v (mat (delta i a k)))⁻¹) '' frame i a u v)
    rw [hgw, inv_unit]
    refine ⟨i, a, u, v * w⁻¹, ?_, ↑w, ⟨k, hgw⟩, w.mul_inv⟩
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, by simp [act, mul_assoc]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, by simp [act, mul_assoc]⟩

private def hall : Set M := Set.range fun k => mat (chart false k)
private theorem hall_center (k : I) : delta false 0 k = chart false k := by
  have hz : chart false 0 = qZero := by decide
  simp [delta, hz, minus, qZero]
private theorem hall_zero : (0 : M) ∈ hall := ⟨0, mat_zero⟩
private theorem hall_one : (1 : M) ∈ hall := ⟨5, mat_one⟩
private theorem hall_covered : Covered hall := by
  refine ⟨false, 0, 1, 1, ?_, hall_one⟩
  simp [frame, hall, hall_center, act]

private theorem hall_regular : IsRegularSet 5 2 hall := by
  have idx : ∀ k : I, key (chart false k) = k := by decide
  have inj : Function.Injective (fun k => mat (chart false k)) := fun k j h => by
    simpa only [idx] using congrArg key (mat_inj h)
  refine ⟨?_, hall_zero, hall_one, ?_, ?_⟩
  · simp [hall, Set.ncard_range_of_injective inj]
  · rintro _ ⟨k, rfl⟩ hk
    have h : k ≠ 0 := by
      rintro rfl
      exact hk mat_zero
    change IsUnit (mat (chart false k))
    rw [← hall_center]
    exact (asUnit _ (differences false 0 k h)).isUnit
  · rintro v hv _ ⟨k, rfl⟩ _ ⟨j, rfl⟩ hkj he
    have h : k ≠ j := fun e => hkj (congrArg (fun t => mat (chart false t)) e)
    let d := asUnit _ (differences false j k h)
    change Matrix.vecMul v (mat (chart false k)) = Matrix.vecMul v (mat (chart false j)) at he
    have hz : Matrix.vecMul v (↑d : M) = 0 := by
      change Matrix.vecMul v (mat (minus (chart false k) (chart false j))) = 0
      rw [mat_sub, Matrix.vecMul_sub, he, sub_self]
    apply hv
    simpa only [Matrix.vecMul_vecMul, d.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul] using
      congrArg (fun z : Fin 2 → F => Matrix.vecMul z (↑d⁻¹ : M)) hz

private def groupSet (G : Subgroup Mˣ) : Set M := (fun g : Mˣ => (g : M)) '' (G : Set Mˣ) ∪ {0}
private theorem group_triple (G : Subgroup Mˣ) {x y z : M}
    (hx : x ∈ groupSet G) (hy : y ∈ groupSet G) (hz : z ∈ groupSet G) :
    x * y⁻¹ * z ∈ groupSet G := by
  rcases hx with ⟨x, hx, rfl⟩ | hx
  · rcases hy with ⟨y, hy, rfl⟩ | hy
    · rcases hz with ⟨z, hz, rfl⟩ | hz
      · rw [inv_unit]
        exact Or.inl ⟨x * y⁻¹ * z, G.mul_mem (G.mul_mem hx (G.inv_mem hy)) hz, rfl⟩
      · obtain rfl : z = 0 := hz
        exact Or.inr (by simp)
    · obtain rfl : y = 0 := hy
      exact Or.inr (by simp)
  · obtain rfl : x = 0 := hx
    exact Or.inr (by simp)

private theorem not_covered (G : Subgroup Mˣ) : ¬ Covered (groupSet G) := by
  rintro ⟨i, a, u, v, hs, -⟩
  let w := witness i a
  let f := fun k => act u v (mat (delta i a k))
  have mem (k : I) : f k ∈ groupSet G := hs ▸ ⟨k, rfl⟩
  have hc := group_triple G (mem w.1) (mem w.2.1) (mem w.2.2)
  rw [hs] at hc
  obtain ⟨k, hk⟩ := hc
  change act u v (mat (delta i a k)) = act u v _ * (act u v _)⁻¹ * act u v _ at hk
  rw [inv_act] at hk
  have eq : act u v (mat (delta i a k)) = act u v (mat (triple i a)) := by
    simpa [act, triple, mat_mul, mul_assoc, w] using hk
  exact missing i a k (mat_inj (act_inj u v eq).symm)

private theorem reachable_covered {R S : Set M} (hR : Covered R)
    (h : Relation.ReflTransGen RegularStep R S) : Covered S := by
  induction h with
  | refl => exact hR
  | tail _ step ih => exact step_covered ih step

/--
Resolved false: the Kourovka Archive answers 10.48(b) "No" (Podufalov): some regular subset is not
equivalent to any subgroup of `GL(V)` together with `0`; the Archive adds that a regular set is
closed with respect to multiplication if and only if the corresponding `(γ, γ)`-transitive plane is
defined over a near-field. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in
Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved
Problems, Problem 10.48 (N. D. Podufalov); resolution: N. D. Podufalov, letter of 13 February 1989,
recorded in the Kourovka Archive, Problem 10.48(b); for (a): N. D. Podufalov, Algebra and Logic 30,
no. 1 (1991), 62-69, Archive answer to (b): "No. A regular set is closed with respect to
multiplication if and only if the corresponding (γ, γ)-transitive plane is defined over a
near-field.".
-/
public theorem regularSetEquivalentToSubgroup_refuted : ¬ regularSetEquivalentToSubgroup := by
  intro h
  obtain ⟨G, path⟩ := h 5 (by decide) 2 hall hall_regular
  exact not_covered G (reachable_covered hall_covered path)

end MathlibExt.Algebra.RegularSetSubgroupEquivalenceKourovka10Problem48Wanted
