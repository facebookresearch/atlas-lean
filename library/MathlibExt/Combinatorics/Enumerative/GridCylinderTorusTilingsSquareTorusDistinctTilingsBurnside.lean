/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import MathlibExt.Combinatorics.Enumerative.SquareGridQuarterTurnOdd
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Burnside count of tilings of the square torus

For a positive side length and a subgroup of the square's dihedral group acting on a finite
set of tile designs with decidable equality, the number of tilings up to translations and
symmetries is the average fixed-tiling count. The proof uses the opposite of the semidirect
product of translations by the linear parts of the square cell symmetries.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 41.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The dihedral action on the cells of the square grid.** For a natural number $n$, let $r$ and
$f$ be the maps of $(\mathbb{Z}/n\mathbb{Z})^2$ (for $n \ge 1$, the cells of the $n \times n$ grid)
given by $r(x, y) = (-1 - y, x)$ (the quarter-turn) and $f(x, y) = (-1 - x, y)$ (the
reflection). The dihedral group of order $8$ has the rotations $r_i$ and the reflections $sr_i$
for $i \in \mathbb{Z}/4\mathbb{Z}$. The action sends $r_i$ to the $i$-fold iterate $r^i$ and $sr_i$
to $f \circ r^i$, where $i$ is read as an integer in $\{0, 1, 2, 3\}$.

Since $f \circ r \circ f = r^{-1}$ on $(\mathbb{Z}/n\mathbb{Z})^2$, this assignment turns the
multiplication of the dihedral group into composition of maps.

The paper writes this action on the right, so $sr_i$ here acts as the paper's $r^i f$; for
example, the paper's $rf$ is the diagonal reflection $(x, y) \mapsto (y, x)$, which is $sr_1$ here.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Definition 2 (p. 6; the dihedral
        action on cells). -/
public def squareCellAction (n : ℕ) : DihedralGroup 4 → ZMod n × ZMod n → ZMod n × ZMod n
  | .r i => (cellR n)^[i.val]
  | .sr i => cellF n n ∘ (cellR n)^[i.val]

private theorem cellAction_one (n : ℕ) (c : ZMod n × ZMod n) :
    squareCellAction n 1 c = c := rfl

private theorem cellAction_mul (n : ℕ) (g h : DihedralGroup 4)
    (c : ZMod n × ZMod n) :
    squareCellAction n (g * h) c = squareCellAction n g (squareCellAction n h c) := by
  rcases g with i | i <;> rcases h with j | j
  · change (cellR n)^[(i + j).val] c = (cellR n)^[i.val] ((cellR n)^[j.val] c)
    rw [ZMod.val_add]
    fin_cases i <;> fin_cases j <;> apply Prod.ext <;>
      norm_num [ZMod.val, cellR, Function.iterate_succ_apply]
  · change cellF n n ((cellR n)^[(j - i).val] c) =
      (cellR n)^[i.val] (cellF n n ((cellR n)^[j.val] c))
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val']
    fin_cases i <;> fin_cases j <;> apply Prod.ext <;>
      norm_num [ZMod.val, cellR, cellF, Function.iterate_succ_apply]
  · change cellF n n ((cellR n)^[(i + j).val] c) =
      cellF n n ((cellR n)^[i.val] ((cellR n)^[j.val] c))
    rw [ZMod.val_add]
    fin_cases i <;> fin_cases j <;> apply Prod.ext <;>
      norm_num [ZMod.val, cellR, cellF, Function.iterate_succ_apply]
  · change (cellR n)^[(j - i).val] c =
      cellF n n ((cellR n)^[i.val] (cellF n n ((cellR n)^[j.val] c)))
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val']
    fin_cases i <;> fin_cases j <;> apply Prod.ext <;>
      norm_num [ZMod.val, cellR, cellF, Function.iterate_succ_apply]

private def linearPart (n : ℕ) (g : DihedralGroup 4) (v : ZMod n × ZMod n) :=
  squareCellAction n g v - squareCellAction n g 0

private theorem cellAction_add (n : ℕ) (g : DihedralGroup 4)
    (c v : ZMod n × ZMod n) :
    squareCellAction n g (c + v) = squareCellAction n g c + linearPart n g v := by
  rcases g with i | i <;> fin_cases i <;>
    apply Prod.ext <;>
    norm_num [squareCellAction, linearPart, ZMod.val, cellR, cellF,
      Function.iterate_succ_apply] <;> ring

private theorem linearPart_add (n : ℕ) (g : DihedralGroup 4)
    (v w : ZMod n × ZMod n) :
    linearPart n g (v + w) = linearPart n g v + linearPart n g w := by
  simp only [linearPart, cellAction_add]
  abel

private theorem linearPart_mul (n : ℕ) (g h : DihedralGroup 4)
    (v : ZMod n × ZMod n) :
    linearPart n (g * h) v = linearPart n g (linearPart n h v) := by
  have hshift := cellAction_add n g (squareCellAction n h 0) (linearPart n h v)
  have hv := cellAction_add n h 0 v
  simp only [zero_add] at hv
  rw [← hv, ← cellAction_mul] at hshift
  change squareCellAction n (g * h) v - squareCellAction n (g * h) 0 = _
  rw [hshift, cellAction_mul]
  abel

private def linearAut (n : ℕ) (g : DihedralGroup 4) :
    (ZMod n × ZMod n) ≃+ (ZMod n × ZMod n) where
  toFun := linearPart n g
  invFun := linearPart n g⁻¹
  left_inv v := by
    rw [← linearPart_mul, inv_mul_cancel]
    simp [linearPart, cellAction_one]
  right_inv v := by
    rw [← linearPart_mul, mul_inv_cancel]
    simp [linearPart, cellAction_one]
  map_add' := linearPart_add n g

private def translationAction (n : ℕ) (R : Subgroup (DihedralGroup 4)) :
    R →* MulAut (Multiplicative (ZMod n × ZMod n)) where
  toFun g := (linearAut n g).toMultiplicative
  map_one' := by
    apply MulEquiv.ext
    intro v
    change linearPart n 1 v.toAdd = v.toAdd
    simp [linearPart, cellAction_one]
  map_mul' g h := by
    apply MulEquiv.ext
    intro v
    exact linearPart_mul n g h v.toAdd

private abbrev TorusGroup (n : ℕ) (R : Subgroup (DihedralGroup 4)) :=
  (Multiplicative (ZMod n × ZMod n) ⋊[translationAction n R] R)ᵐᵒᵖ

@[instance_reducible] private def actOnSquareTilings {T : Type*} (n : ℕ)
    (R : Subgroup (DihedralGroup 4)) [MulAction R T] :
    MulAction (TorusGroup n R) (ZMod n × ZMod n → T) where
  smul s F := fun c => s.unop.right⁻¹ • F (s.unop.left.toAdd + squareCellAction n s.unop.right c)
  one_smul F := by
    funext c
    change (1 : R)⁻¹ • F (0 + squareCellAction n 1 c) = F c
    simp [cellAction_one]
  mul_smul s t F := by
    funext c
    change (t.unop.right * s.unop.right)⁻¹ •
      F (t.unop.left.toAdd + linearPart n t.unop.right s.unop.left.toAdd +
        squareCellAction n (t.unop.right * s.unop.right) c) =
      s.unop.right⁻¹ • (t.unop.right⁻¹ •
        F (t.unop.left.toAdd + squareCellAction n t.unop.right
          (s.unop.left.toAdd + squareCellAction n s.unop.right c)))
    rw [mul_inv_rev, mul_smul, cellAction_mul, add_comm s.unop.left.toAdd,
      cellAction_add]
    congr 3
    abel

/-- **Burnside count of tilings of the square torus.** Let $n$ be a positive integer and let $T$
be a finite set of tile designs. Let $\rho(x, y) = (-1-y, x)$ and $\phi(x, y) = (-1-x, y)$ on the
cells $(\mathbb{Z}/n\mathbb{Z})^2$ of the $n \times n$ torus, and let the dihedral group
$D_8 = \langle r, f \rangle$ of the square act on cells by $r^i \cdot c = \rho^i(c)$ and
$fr^i \cdot c = \phi(\rho^i(c))$ for $i \in \mathbb{Z}/4\mathbb{Z}$. Let $R$ be a subgroup of
$D_8$ that acts on $T$, and write $g \cdot d$ for the action of $g \in R$ on a design $d \in T$.
Call two tilings $F, F' : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ equivalent when they are related by
the equivalence relation generated by: $F'(c) = g^{-1} \cdot F(g \cdot (c + v))$ for every cell
$c$, for some $v \in (\mathbb{Z}/n\mathbb{Z})^2$ and $g \in R$. Then the number of equivalence
classes is
$$\frac{1}{n^2 |R|} \sum_{g \in R} \sum_{v \in (\mathbb{Z}/n\mathbb{Z})^2} N(g, v),$$
where $N(g, v)$ is the number of tilings $F$ with $F(g \cdot (c + v)) = g \cdot F(c)$ for every
cell $c$; the inner sum is the torus shift sum of $g$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 41
        (`jis-2024-24.6.1-thm-41`). -/
public theorem squareTorus_distinctTilings_burnside {T : Type*} [Fintype T]
    [DecidableEq T] (n : ℕ) [NeZero n]
    (R : Subgroup (DihedralGroup 4)) [DecidablePred (· ∈ R)] [MulAction R T] :
    (Nat.card (Quot fun F F' : ZMod n × ZMod n → T =>
        ∃ v : ZMod n × ZMod n, ∃ g : R, ∀ c, F' c = g⁻¹ • F (squareCellAction n g (c + v))) : ℚ) =
      1 / (n ^ 2 * Nat.card R) * ∑ g : R,
        (torusShiftSum n n (squareCellAction n g) (MulAction.toPerm g : Equiv.Perm T) : ℚ)
    := by
  classical
  let A := TorusGroup n R
  let X := ZMod n × ZMod n → T
  let : MulAction A X := actOnSquareTilings n R
  let e : A ≃ R × (ZMod n × ZMod n) :=
    { toFun s := (s.unop.right, (linearAut n s.unop.right).symm s.unop.left.toAdd)
      invFun p := MulOpposite.op ⟨Multiplicative.ofAdd ((linearAut n p.1) p.2), p.1⟩
      left_inv s := by
        apply MulOpposite.unop_injective
        apply SemidirectProduct.ext
        · change Multiplicative.ofAdd ((linearAut n s.unop.right)
            ((linearAut n s.unop.right).symm s.unop.left.toAdd)) = s.unop.left
          simp
        · rfl
      right_inv p := by
        apply Prod.ext
        · rfl
        · exact (linearAut n p.1).symm_apply_apply p.2 }
  let : Fintype A := Fintype.ofEquiv _ e.symm
  have hcell (s : A) (c : ZMod n × ZMod n) :
      s.unop.left.toAdd + squareCellAction n s.unop.right c =
        squareCellAction n (e s).1 (c + (e s).2) := by
    rw [cellAction_add]
    change s.unop.left.toAdd + squareCellAction n s.unop.right c =
      squareCellAction n s.unop.right c +
        (linearAut n s.unop.right) ((linearAut n s.unop.right).symm s.unop.left.toAdd)
    rw [AddEquiv.apply_symm_apply, add_comm]
  let Ω := Quotient (MulAction.orbitRel A X)
  let : Fintype Ω := Fintype.ofFinite Ω
  let (s : A) : Fintype (MulAction.fixedBy X s) := Fintype.ofFinite _
  let o : (Quot fun F F' : X => ∃ v : ZMod n × ZMod n, ∃ g : R,
      ∀ c, F' c = g⁻¹ • F (squareCellAction n g (c + v))) ≃ Ω :=
    Quot.congrRight fun F F' => by
      refine (show _ ↔ MulAction.orbitRel A X F' F from ?_).trans
        ⟨(MulAction.orbitRel A X).iseqv.symm, (MulAction.orbitRel A X).iseqv.symm⟩
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨v, g, h⟩
        refine ⟨e.symm (g, v), funext fun c => ?_⟩
        change (e.symm (g, v)).unop.right⁻¹ •
          F ((e.symm (g, v)).unop.left.toAdd +
            squareCellAction n (e.symm (g, v)).unop.right c) = F' c
        rw [hcell, e.apply_symm_apply]
        exact (h c).symm
      · rintro ⟨s, h⟩
        refine ⟨(e s).2, (e s).1, fun c => ?_⟩
        have hc := (congrFun h c).symm
        change F' c = s.unop.right⁻¹ •
          F (s.unop.left.toAdd + squareCellAction n s.unop.right c) at hc
        rw [hcell] at hc
        exact hc
  have hfixed (s : A) : Fintype.card (MulAction.fixedBy X s) =
      fixedTilingCount
        (fun c : ZMod n × ZMod n => squareCellAction n (e s).1 (c + (e s).2))
        (MulAction.toPerm (e s).1 : Equiv.Perm T) := by
    unfold fixedTilingCount
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro F
    rw [MulAction.mem_fixedBy, funext_iff]
    apply forall_congr'
    intro c
    change (s.unop.right⁻¹ • F (s.unop.left.toAdd + squareCellAction n s.unop.right c) =
      F c) ↔ _
    rw [hcell]
    exact inv_smul_eq_iff
  have hsum : (∑ g : R, torusShiftSum n n (squareCellAction n g)
      (MulAction.toPerm g : Equiv.Perm T)) = Fintype.card Ω * Fintype.card A := by
    rw [← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A X]
    simp only [torusShiftSum, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ hfixed).symm
  have hcard : Fintype.card A = n ^ 2 * Nat.card R := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
      ← Nat.card_eq_fintype_card (α := R), ZMod.card]
    ring
  have hne : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum' := congrArg (fun k : ℕ => (k : ℚ)) hsum
  push_cast at hsum'
  rw [Nat.card_congr o, Nat.card_eq_fintype_card, hsum',
    ← Nat.cast_pow, ← Nat.cast_mul, ← hcard]
  field_simp

end

end MetaMathlibExt
