/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.LabeledDigraph
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Logic.Function.Iterate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Directed line graphs and oriented spanning trees

Use outgoing row Laplacians and orient forests toward their roots. A loop may be a line
graph vertex but cannot be a selected tree edge. Arc identities distinguish parallel edges.
The determinant expansion selects one row contribution at each vertex. It vanishes for
a cyclic choice and is triangular for a forest. On the line graph, keeping one incoming
arc per target separates the base determinant from diagonal factors without division.
-/
namespace MetaMathlibExt.LabeledDigraph.LineTrees
open Matrix Finset Polynomial
variable {V E L R : Type*} (G : LabeledDigraph V E L)

/-- **Directed line graph.** Vertices are arc identities. An arc from $e$ to $f$ exists
when the target of $e$ is the source of $f$; its label here is that of $f$.

Source: L. Levine, [*Sandpile groups and spanning trees of directed line graphs*, §1, p. 1](https://arxiv.org/pdf/0906.2809v2#page=1). -/
@[expose] public def line : LabeledDigraph E (Σ e : E, {f : E // G.src f = G.tgt e}) L :=
  ⟨Sigma.fst, fun p => p.2.val, fun p => G.label p.2.val⟩

private abbrev Out (v : V) := {e : E // G.src e = v}
/-- **Choice of an outgoing forest arc or a root.** Each nonroot chooses one actual
outgoing arc; a root chooses none. The termination condition distinguishes directed
forests from choices containing directed cycles.

Source: Chebotarev and Shamis, [Theorem 3, p. 4, and Appendix, Lemmas 3–4, p.
7](https://arxiv.org/pdf/math/0602575v2#page=7), identify prescribed-root principal minors and
the coefficient for exactly $k$ roots. Their forests diverge from the roots; reversing each arc
gives the convention here. -/
public abbrev Choice := ∀ v, Option {e : E // G.src e = v}
private def follow (p : Choice G) (v : V) := (p v).elim v (fun e => G.tgt e.val)

/-- **Rooted directed forest condition.** The selected outgoing arcs lead from every
vertex to a vertex with no selected arc. Such choices are precisely spanning forests
oriented toward their roots, including isolated roots.

Source: Chebotarev and Shamis, [Theorem 3, p. 4, and Appendix, Lemmas 3–4, p.
7](https://arxiv.org/pdf/math/0602575v2#page=7), identify prescribed-root principal minors and
the coefficient for exactly $k$ roots. Their forests diverge from the roots; reversing each arc
gives the convention here. -/
public def Terminates (p : Choice G) : Prop :=
  ∀ v, ∃ n : ℕ, (p ((fun u => (p u).elim u (fun e => G.tgt e.val))^[n] v)).isNone

variable [DecidableEq V] [Fintype E]
/-- **Outgoing weight at a vertex.** Sum all weights of arcs leaving that vertex,
including loops. The weights may be formal elements of any commutative ring.

Source: Levine, [Theorem 1.1, equation (1), p. 2](https://arxiv.org/pdf/0906.2809v2#page=2). -/
@[expose] public def mass [AddCommMonoid R] (w : E → R) (v : V) := ∑ e : {e // G.src e = v}, w e.val

/-- **Root-weighted directed Laplacian.** Its row at $v$ is $z_v$ times the $v$-th unit
row plus the sum of $w_e(\delta_v-\delta_{t(e)})$ over outgoing arcs. A loop contributes
zero. This is the outgoing-row convention with positive Laplacian diagonal.

Source: Levine, [§2, pp. 4–5](https://arxiv.org/pdf/0906.2809v2#page=5), for the weighted Laplacian; root weights give the diagonal shift. -/
@[expose] public def shifted [CommRing R] (w : E → R) (z : V → R) : Matrix V V R :=
  Matrix.of fun i j => (if i = j then z i + mass G w i else 0) -
    ∑ e : {e // G.src e = i}, if G.tgt e.val = j then w e.val else 0

variable [Fintype V] [CommRing R]
private def unitRow (i : V) : V → R := fun j => if i = j then 1 else 0
private def row (i : V) (c : Option (Out G i)) : V → R := match c with
  | none => unitRow i
  | some e => unitRow i - unitRow (G.tgt e.val)
private def weight (w : E → R) (z : V → R) (i : V) (c : Option (Out G i)) : R :=
  c.elim (z i) (fun e => w e.val)

omit [Fintype V] in
private lemma row_sum (w : E → R) (z : V → R) (i : V) :
    (shifted G w z).row i = ∑ c : Option (Out G i), weight G w z i c • row G i c := by
  funext j; simp only [Fintype.sum_option, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    shifted, Matrix.row_apply, Matrix.of_apply, weight, row, Option.elim, Pi.sub_apply, unitRow,
    mul_sub,
    mul_ite, mul_one, mul_zero, sum_sub_distrib]; split_ifs <;> simp_all [mass]; ring

private abbrev mat (p : Choice G) : Matrix V V R := Matrix.of fun i => row G i (p i)
omit [Fintype E] in
private lemma good_det (p : Choice G) (good : Terminates G p) :
    (mat G p : Matrix V V R).det = 1 := by
  classical
  have reach (i) : ∃ n : ℕ, (p ((follow G p)^[n] i)).isNone := good i
  let h (i : V) := Nat.find (reach i)
  have down (i : V) (e : Out G i) (edge : p i = some e) : h (G.tgt e.val) < h i := by
    have endpt := Nat.find_spec (reach i); change (p ((follow G p)^[h i] i)).isNone = true at endpt
    cases hn : h i with
    | zero => rw [hn, Function.iterate_zero_apply, edge] at endpt; contradiction
    | succ n =>
      have nxt : follow G p i = G.tgt e.val := by unfold follow; rw [edge]; rfl
      rw [hn, Function.iterate_succ_apply, nxt] at endpt
      exact Nat.lt_succ_of_le (Nat.find_min' (reach _) endpt)
  -- Order the rows by decreasing distance to a root; equal-height blocks are identities.
  let key (i : V) : ℤ := -(h i : ℤ)
  have entry {i j : V} (ne : i ≠ j) (le : h i ≤ h j) : (mat G p : Matrix V V R) i j = 0 := by
    cases eq : p i with
    | none => simp [mat, row, eq, unitRow, ne]
    | some e =>
      have diff : G.tgt e.val ≠ j := fun same => (Nat.not_lt_of_ge le) (same ▸ down i e eq)
      simp [mat, row, eq, unitRow, ne, diff]
  have tri : (mat G p : Matrix V V R).BlockTriangular key := by
    intro i j lt; change -(h j : ℤ) < -(h i : ℤ) at lt
    exact entry (fun eq => by subst j; omega) (by omega)
  rw [tri.det]; apply prod_eq_one; intro a _
  have block : (mat G p : Matrix V V R).toSquareBlock key a = 1 := by
    ext i j; change (mat G p : Matrix V V R) i.val j.val = _
    by_cases same : i = j
    · subst j; rw [Matrix.one_apply_eq]; cases eq : p i.val with
      | none => simp [mat, row, unitRow, eq]
      | some e =>
        have ne : G.tgt e.val ≠ i.val := fun same => by
          have lt := down _ e eq; rw [same] at lt; omega
        simp [mat, row, unitRow, eq, ne]
    · rw [Matrix.one_apply_ne same]; have hkey := i.prop.trans j.prop.symm
      dsimp only [key] at hkey; exact entry (fun eq => same (Subtype.ext eq)) (by omega)
  simp [block]

omit [Fintype E] in
private lemma bad_det (p : Choice G) (bad : ¬Terminates G p) :
    (mat G p : Matrix V V R).det = 0 := by
  classical
  -- The indicator of the vertices trapped away from all roots is a null vector.
  let hit (i : V) := ∃ n : ℕ, (p ((follow G p)^[n] i)).isNone
  let v (i : V) : R := if hit i then 0 else 1
  obtain ⟨i, off⟩ : ∃ i, ¬hit i := Classical.not_forall.mp bad
  have zero : (mat G p : Matrix V V R) *ᵥ v = 0 := by
    funext j; change (∑ u, row G j (p j) u * v u) = 0
    have dot (k) : (∑ u, (unitRow k u : R) * v u) = v k := by simp [unitRow, ite_mul]
    cases eq : p j with
    | none =>
      change ∑ u, unitRow j u * v u = 0; rw [dot]
      have ok : hit j := ⟨0, by change (p j).isNone = true; rw [eq]; rfl⟩
      simp [v, ok]
    | some e =>
      have nxt : follow G p j = G.tgt e.val := by unfold follow; rw [eq]; rfl
      have same : hit j ↔ hit (G.tgt e.val) := by
        constructor
        · rintro ⟨_ | n, h⟩
          · simp [eq] at h
          · refine ⟨n, ?_⟩; rw [← nxt]; exact h
        · rintro ⟨n, h⟩; refine ⟨n + 1, ?_⟩; rw [Function.iterate_succ_apply, nxt]; exact h
      change ∑ u, (unitRow j u - unitRow (G.tgt e.val) u) * v u = 0
      simp only [sub_mul, sum_sub_distrib, dot, v, same, sub_self]
  apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors zero (i := i)
  simp [v, off]

open scoped Classical in
private lemma forest_expansion (w : E → R) (z : V → R) : (shifted G w z).det =
    ∑ p : Choice G, if Terminates G p then ∏ v, weight G w z v (p v) else 0 := by
  classical
  change detRowAlternating (shifted G w z).row = _; rw [funext (row_sum G w z)]
  change detRowAlternating.toMultilinearMap (fun i =>
    ∑ c : Option (Out G i), weight G w z i c • row G i c) = _
  rw [MultilinearMap.map_sum]
  apply sum_congr rfl; intro p _; rw [MultilinearMap.map_smul_univ]
  change (∏ i, weight G w z i (p i)) * (mat G p : Matrix V V R).det = _
  by_cases good : Terminates G p <;> simp [good, good_det, bad_det]

section Compression
variable {U : Type*} [Fintype U] [DecidableEq U]
private def select (t : U → V) : Matrix U V R := .of fun i j => if t i = j then 1 else 0
omit [Fintype U] [DecidableEq U] in
private lemma pick (t : U → V) {T : Type*} (B : Matrix V T R) (i : U) (j : T) :
    ((select t : Matrix U V R) * B) i j = B (t i) j := by simp [select, Matrix.mul_apply, ite_mul]

private lemma block_reduce (t : U → V) (h : V → R) (B : Matrix V V R) (C : Matrix V U R) :
    let J : Matrix U V R := select t
    let H := diagonal h; let D := diagonal (h ∘ t)
    (fromBlocks (H - B) (-C) (-(J * B)) (D - J * C)).det =
    (H - (B + C * J)).det * ∏ i, h (t i) := by
  intro J H D
  have comm : D * J = J * H := by
    ext i j; rw [diagonal_mul, mul_diagonal]; by_cases eq : t i = j <;> simp [J, select, eq]
  let P := fromBlocks (1 : Matrix V V R) (0 : Matrix V U R) J (1 : Matrix U U R)
  let T := fromBlocks (1 : Matrix V V R) (0 : Matrix V U R) (-J) (1 : Matrix U U R)
  let M := fromBlocks (H - B) (-C) (-(J * B)) (D - J * C)
  have inv : P * T = 1 := by simp [P, T, fromBlocks_multiply, fromBlocks_one]
  have conj : T * (M * P) = fromBlocks (H - (B + C * J)) (-C) 0 D := by
    simp only [T, M, P, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub,
      comm, Matrix.mul_assoc, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.sub_mul]
    congr 1 <;> abel
  have det := congrArg Matrix.det conj
  rw [det_mul, det_mul, show T.det * (M.det * P.det) = M.det * (P.det * T.det) by ring,
    ← det_mul, inv, det_one, mul_one, det_fromBlocks_zero₂₁, det_diagonal] at det
  exact det

private abbrev Other {A : Type*} (t : A → V) (s : V → A) := {e : A // s (t e) ≠ e}
private def split {A : Type*} [DecidableEq A] (t : A → V) (s : V → A) (right : ∀ v, t (s v) = v) :
    V ⊕ Other t s ≃ A where
  toFun := Sum.elim s Subtype.val
  invFun e := if h : s (t e) = e then .inl (t e) else .inr ⟨e, h⟩
  left_inv := by
    rintro (v | e)
    · simp [right]
    · simp [e.prop]
  right_inv e := by by_cases eq : s (t e) = e <;> simp [eq]

private lemma det_lift [DecidableEq E] (t : E → V) (s : V → E) (right : ∀ v, t (s v) = v)
    (h : V → R) (W : Matrix V E R) :
    (diagonal (h ∘ t) - select t * W).det =
    (diagonal h - W * select t).det * ∏ i : Other t s, h (t i.val) := by
  classical
  let U := Other t s; let e := split t s right
  let B : Matrix V V R := .of fun i j => W i (s j)
  let C : Matrix V U R := .of fun i j => W i j.val
  let f : U → V := fun i => t i.val; let J : Matrix U V R := select f
  let M := diagonal (h ∘ t) - select t * W
  have base : W * select t = B + C * J := by
    ext i j
    rw [Matrix.mul_apply, ← e.sum_comp (fun k => W i k * select t k j), Fintype.sum_sum_type]
    change (∑ v, W i (s v) * (if t (s v) = j then 1 else 0)) + _ = _
    simp only [right, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]; rfl
  have idx (v : V) (u : U) : s v ≠ u.val := fun eq => u.prop (by rw [← eq, right])
  have inj : Function.Injective s := Function.LeftInverse.injective right
  have form : M.reindex e.symm e.symm =
      fromBlocks (diagonal h - B) (-C) (-(J * B)) (diagonal (h ∘ f) - J * C) := by
    ext (i | i) (j | j)
    · change M (s i) (s j) = _ - _; simp [M, pick, B, right, diagonal_apply, inj.eq_iff]
    · change M (s i) j.val = -_; simp [M, pick, C, right, idx]
    · change M i.val (s j) = -((J * B) i j); simp [M, pick, B, J, f, Ne.symm (idx j i)]
    · change M i.val j.val = _ - (J * C) i j
      simp [M, pick, C, J, f, diagonal_apply]; split_ifs <;> grind
  rw [← det_reindex_self e.symm M, form, block_reduce, base]

private lemma product_others [DecidableEq E] (t : E → V) (s : V → E)
    (right : ∀ v, t (s v) = v) (h : V → R) :
    (∏ i : Other t s, h (t i.val)) = ∏ v, h v ^ ((univ.filter fun e => t e = v).card - 1) := by
  classical
  rw [← Fintype.prod_fiberwise' (fun e : Other t s => t e.val) h]
  apply prod_congr rfl; intro v _; rw [prod_const]
  let all := univ.filter (fun e => t e = v)
  let f : {e : Other t s // t e.val = v} ≃ ↥(all.erase (s v)) := {
    toFun e := ⟨e.val.val, mem_erase.mpr ⟨fun eq => e.val.prop (by rw [e.prop, eq]),
      mem_filter.mpr ⟨mem_univ _, e.prop⟩⟩⟩
    invFun e := by
      obtain ⟨ne, mem⟩ := mem_erase.mp e.prop; have tv := (mem_filter.mp mem).2
      exact ⟨⟨e.val, by rw [tv]; exact Ne.symm ne⟩, tv⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [card_univ, Fintype.card_congr f, Fintype.card_coe,
    card_erase_of_mem (show s v ∈ all by simp [all, right])]

end Compression

variable [DecidableEq E]
private def outgoingMatrix (w : E → R) : Matrix V E R :=
  .of fun i e => if G.src e = i then w e else 0
omit [Fintype V] [DecidableEq E] in
private lemma base_shift (w : E → R) (z : V → R) : shifted G w z =
    diagonal (fun v => z v + mass G w v) - outgoingMatrix G w * select G.tgt := by
  ext i j
  simp only [shifted, Matrix.of_apply, Matrix.sub_apply, diagonal_apply, Matrix.mul_apply,
    outgoingMatrix, select]
  congr 1
  rw [← Finset.sum_subtype (p := fun e => G.src e = i) (univ.filter (fun e => G.src e = i))
    (fun _ => by simp) (fun e => if G.tgt e = j then w e else 0)]
  rw [sum_filter]; apply sum_congr rfl; intro e _; split_ifs <;> simp

private def lineOut (e : E) : Out (line G) e ≃ Out G (G.tgt e) where
  toFun := by rintro ⟨⟨e', f⟩, eq⟩; change e' = e at eq; subst e'; exact f
  invFun f := ⟨⟨e, f⟩, rfl⟩
  left_inv := by rintro ⟨⟨e', f⟩, eq⟩; change e' = e at eq; subst e'; rfl
  right_inv _ := rfl
private lemma line_shift (w : E → R) (z : V → R) : shifted (line G) (w ∘ (line G).tgt) (z ∘ G.tgt) =
    diagonal ((fun v => z v + mass G w v) ∘ G.tgt) - select G.tgt * outgoingMatrix G w := by
  ext i j; rw [Matrix.sub_apply, pick]
  simp only [shifted, Matrix.of_apply, diagonal_apply, Function.comp_apply]
  have sum (g : E → R) : (∑ e : Out (line G) i, g ((line G).tgt e.val)) =
      ∑ e : Out G (G.tgt i), g e.val :=
    ((lineOut G i).symm.sum_comp _).symm
  have massEq : mass (line G) (w ∘ (line G).tgt) i = mass G w (G.tgt i) := sum _
  rw [massEq]; congr 1
  change ∑ e : Out (line G) i, (fun f => if f = j then w f else 0) ((line G).tgt e.val) = _
  rw [sum (fun f => if f = j then w f else 0)]; by_cases eq : G.src j = G.tgt i
  · let j' : Out G (G.tgt i) := ⟨j, eq⟩
    have h (e : Out G (G.tgt i)) : e.val = j ↔ e = j' :=
      ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
    simp [h, outgoingMatrix, eq, j']
  · have h (e : Out G (G.tgt i)) : e.val ≠ j := fun same => eq (same ▸ e.prop)
    simp [h, outgoingMatrix, eq]

/-- **Directed line-graph Laplacian factorization.** Give a transition $(e,f)$ weight
$w_f$. Put vertex weight $z_v$ at $v$ and pull it back to $e$ by $t(e)$. If every vertex
has an incoming arc, the shifted line determinant is the shifted base determinant times
$\prod_v(z_v+\sum_{s(e)=v}w_e)^{d^-(v)-1}$. This identity over a commutative ring needs
neither nonzero weights nor strongly connected components. Loops are retained.

Source: Levine, [§2, proof of Theorem 1.1, pp. 5–6](https://arxiv.org/pdf/0906.2809v2#page=5),
for the invariant target fibers and scalar characteristic factors. The diagonal shift here
varies by vertex. -/
public theorem line_determinant (onto : Function.Surjective G.tgt) (w : E → R) (z : V → R) :
    (shifted (line G) (w ∘ (line G).tgt) (z ∘ G.tgt)).det = (shifted G w z).det *
      ∏ v, (z v + mass G w v) ^ ((univ.filter (fun e => G.tgt e = v)).card - 1) := by
  classical
  choose s right using onto
  rw [line_shift, base_shift, det_lift _ s right]; congr 1
  exact product_others G.tgt s right (fun v => z v + mass G w v)

/-- **Root set of a directed forest choice.** Precisely the vertices with no selected
outgoing arc. For a terminating choice, having one root means all arcs lead to that root.

Source: Chebotarev and Shamis, [Theorem 3, p. 4, and Appendix, Lemmas 3–4, p.
7](https://arxiv.org/pdf/math/0602575v2#page=7), identify prescribed-root principal minors and
the coefficient for exactly $k$ roots. Their forests diverge from the roots; reversing each arc
gives the convention here. -/
@[expose] public def roots (p : Choice G) : Finset V := univ.filter fun v => (p v).isNone

/-- **Directed spanning forest enumerator with prescribed root count.** Sum over all
terminating choices with exactly $k$ roots. Multiply the weights of the selected arcs
and the individual markers of the roots. At $k=1$ this is the rooted spanning-tree
enumerator; all-one markers sum over all possible roots.

Source: Chebotarev and Shamis, [Theorem 3, p. 4, and Appendix, Lemmas 3–4, p.
7](https://arxiv.org/pdf/math/0602575v2#page=7), identify prescribed-root principal minors and
the coefficient for exactly $k$ roots. Their forests diverge from the roots; reversing each arc
gives the convention here. Here each root set is marked by the product of its individual root
weights. The resulting integral polynomial identity specializes to any commutative ring. -/
public noncomputable def forestWeight (w : E → R) (u : V → R) (k : ℕ) : R := by
  classical
  exact ∑ p : Choice G, if Terminates G p ∧ (roots G p).card = k then
    ∏ v, (p v).elim (u v) (fun e => w e.val) else 0

omit [DecidableEq E] in
/-- **Directed matrix-forest coefficient formula.** Weight arcs by $w_e$ and let the
root at $v$ carry $Xu_v$. The coefficient of $X^k$ in the shifted outgoing Laplacian
determinant is the weight of forests with exactly $k$ roots. This uses no positivity
or characteristic assumption on the coefficient ring.

Source: Chebotarev and Shamis, [Theorem 3, p. 4, and Appendix, Lemmas 3–4, p.
7](https://arxiv.org/pdf/math/0602575v2#page=7), identify prescribed-root principal minors and
the coefficient for exactly $k$ roots. Their forests diverge from the roots; reversing each arc
gives the convention here. They credit Fiedler and Sedláček for Lemma 3 and [relate Theorem 3
to Chaiken’s all-minors theorem on p. 4](https://arxiv.org/pdf/math/0602575v2#page=4). Levine,
[§2, Theorems 2.1 and 2.2, pp. 5 and 7](https://arxiv.org/pdf/0906.2809v2#page=5), for the
degree-one coefficient and the cofactor at a single root. Here each root set is marked by the
product of its individual root weights. The resulting integral polynomial identity specializes
to any commutative ring. -/
public theorem forest_coefficient (w : E → R) (u : V → R) (k : ℕ) :
    ((shifted G (fun e => C (w e)) (fun v => X * C (u v))).det).coeff k = forestWeight G w u k := by
  classical
  rw [forest_expansion, finsetSum_coeff, forestWeight]; apply sum_congr rfl; intro p _
  by_cases ok : Terminates G p
  · simp only [ok, ↓reduceIte, true_and]
    have factor (i : V) : weight G (fun e => C (w e)) (fun v => X * C (u v)) i (p i) =
        C (weight G w u i (p i)) * (if i ∈ roots G p then X else 1) := by
      have mem : i ∈ roots G p ↔ (p i).isNone = true := by simp [roots]
      rw [if_congr mem rfl rfl]; cases p i <;> simp only [weight, Option.elim, Option.isNone,
        ↓reduceIte, Bool.false_eq_true, mul_one]; ring
    simp_rw [factor]; rw [prod_mul_distrib, ← map_prod]
    have power : (∏ i, if i ∈ roots G p then (X : R[X]) else 1) = X ^ (roots G p).card := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [power, coeff_C_mul, coeff_X_pow]
    simp only [mul_ite, mul_one, mul_zero, eq_comm (a := k), weight]
  · simp [ok]

omit [DecidableEq E] in
private lemma constant_zero [Nonempty V] (w : E → R) (u : V → R) : forestWeight G w u 0 = 0 := by
  classical
  apply sum_eq_zero; intro p _; by_cases ok : Terminates G p
  · obtain ⟨n, hit⟩ := ok (Classical.arbitrary V)
    have ne : (roots G p).Nonempty := ⟨_, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
    simp [ok, card_ne_zero.mpr ne]
  · simp [ok]

/-- **Levine's weighted directed line-graph tree formula.** If no vertex is a source,
weight a line transition into edge $f$ by $w_f$. The line-graph spanning-tree weight
is the base tree weight times the product of outgoing weight sums to the powers
$d^-(v)-1$. More precisely a line root $e$ may be marked by $u_{t(e)}$, and the base
root $v$ by $u_v$. Taking a single nonzero marker thus selects a whole target fiber,
not a particular edge within it.

Source: Levine, [Theorem 1.1, (1)–(2), p. 2](https://arxiv.org/pdf/0906.2809v2#page=2), for the
weighted total and its unweighted specialization (Knuth). The [§2 proof, pp.
5–6](https://arxiv.org/pdf/0906.2809v2#page=5), separates the incoming fibers. Here a marker at
a base vertex selects the whole line-root fiber over that target. -/
public theorem levine (onto : Function.Surjective G.tgt) (w : E → R) (u : V → R) :
    forestWeight (line G) (w ∘ (line G).tgt) (u ∘ G.tgt) 1 = forestWeight G w u 1 *
      ∏ v, mass G w v ^ ((univ.filter (fun e => G.tgt e = v)).card - 1) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    have : IsEmpty E := Function.isEmpty G.src
    simp [forestWeight, roots]
  | inr h =>
    let F := (shifted G (fun e => C (w e)) (fun v => X * C (u v))).det
    let P := ∏ v, (X * C (u v) + mass G (fun e => C (w e)) v) ^
      ((univ.filter fun e => G.tgt e = v).card - 1)
    have fac := congrArg (fun p : R[X] => p.coeff 1)
      (line_determinant G onto (fun e => C (w e)) (fun v => X * C (u v)))
    rw [← forest_coefficient, ← forest_coefficient]; change _ = F.coeff 1 * _
    change _ = (F * P).coeff 1 at fac; refine fac.trans ?_
    have zero : F.coeff 0 = 0 := (forest_coefficient G w u 0).trans (constant_zero G w u)
    have eval : P.coeff 0 = ∏ v, mass G w v ^ ((univ.filter (fun e => G.tgt e = v)).card - 1) := by
      rw [coeff_zero_eq_eval_zero]
      simp [P, mass, eval_prod, eval_finsetSum, eval_pow, eval_add, eval_mul]
    simp [Polynomial.mul_coeff_one, zero, eval]

/-- **Knuth's unweighted count for directed line graphs.** With no sources, each
oriented spanning tree of the base contributes the factor $\prod_v d^+(v)^{d^-(v)-1}$
to the total count on the line graph. The counts include all choices of root; loops
and parallel arcs are permitted and $0^0=1$.

Source: Levine, [Theorem 1.1, specialization (2), p. 2](https://arxiv.org/pdf/0906.2809v2#page=2), crediting D. E. Knuth for the count in a different form. -/
public theorem knuth (onto : Function.Surjective G.tgt) :
    forestWeight (line G) (fun _ => (1 : ℤ)) (fun _ => 1) 1 =
    forestWeight G (fun _ => (1 : ℤ)) (fun _ => 1) 1 * ∏ v,
      (Fintype.card {e // G.src e = v} : ℤ) ^ ((univ.filter (fun e => G.tgt e = v)).card - 1) := by
  simpa [mass, Function.comp_def] using levine G onto (fun _ => (1 : ℤ)) (fun _ => 1)

private def basisRow {S : Type*} [DecidableEq S] (i : S) : S → R := Pi.single i 1
private abbrev zeroShift (w : E → R) := shifted G w (fun _ => 0)
omit [DecidableEq E] in
private lemma sum_zero_row (w : E → R) (i : V) : ∑ j, zeroShift G w i j = 0 := by
  simp only [zeroShift, shifted, Matrix.of_apply, zero_add, sum_sub_distrib,
    sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_comm]; simp [mass]
private lemma zero_det {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S R) (i : S)
    (h : ∀ x, ∑ y, M x y = 0) : M.det = 0 := by
  apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := fun _ => 1) (i := i)
  · funext x; simpa [Matrix.mulVec, dotProduct] using h x
  · exact one_mem _

omit [DecidableEq E] in
private lemma adj_same (w : E → R) (i j : V) :
    (zeroShift G w).adjugate i j = (zeroShift G w).adjugate j j := by
  let M := zeroShift G w; let b : V → R := basisRow i - basisRow j
  have zero : (M.updateRow j b).det = 0 := by
    apply zero_det _ j; intro x; by_cases eq : x = j
    · subst x; simp [b, basisRow, Pi.single_apply, sum_sub_distrib]
    · simpa [Matrix.updateRow_ne eq] using sum_zero_row G w x
  rw [adjugate_apply, adjugate_apply,
    show Pi.single i (1 : R) = b + Pi.single j 1 by simp [b, basisRow]]
  rw [det_updateRow_add, zero, zero_add]

omit [DecidableEq E] in
/-- **Rooted directed matrix-tree cofactor.** Mark exactly one possible root. The sum of
weights of trees directed to that root is the corresponding diagonal cofactor of the
outgoing Laplacian. The statement holds also at a sink or on a disconnected graph.

Source: Levine, [Theorem 2.2, p. 7](https://arxiv.org/pdf/0906.2809v2#page=7), with the positive outgoing Laplacian convention. -/
public theorem rooted_cofactor (w : E → R) (r : V) :
    forestWeight G w (fun v => if v = r then 1 else 0) 1 =
    (shifted G w (fun _ => 0)).adjugate r r := by
  classical
  let M := zeroShift G w; let A := M.map C
  let u (v : V) : R := if v = r then 1 else 0
  have castIf (q : Prop) [Decidable q] (v : R) :
      (C (if q then v else 0) : R[X]) = if q then C v else 0 := by
    split_ifs <;> simp
  have linear : shifted G (fun e => C (w e)) (fun v => X * C (u v)) =
      A.updateRow r (A r + X • Pi.single r (1 : R[X])) := by
    apply Matrix.ext; intro i j; by_cases atRoot : i = r
    · subst i; simp [A, M, u, shifted, mass, Matrix.map_apply, Pi.single_apply, castIf]
      split_ifs <;> simp_all; abel
    · rw [Matrix.updateRow_ne atRoot]
      simp [A, M, u, atRoot, shifted, mass, map_sum, Matrix.map_apply, castIf]
  rw [← forest_coefficient, linear, det_updateRow_add, updateRow_eq_self,
    det_updateRow_smul, ← adjugate_apply]
  have mapA : A.adjugate r r = C (M.adjugate r r) := by
    rw [show A = C.mapMatrix M from rfl, ← RingHom.map_adjugate]; rfl
  rw [show A.det = C M.det from (RingHom.map_det C M).symm, mapA]; simp [M]

private abbrev Rem (a : E) := {e : E // e ≠ a}
private lemma minor_root {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S R) (a : S) :
    M.adjugate a a = (M.submatrix (Subtype.val : {i // i ≠ a} → S) Subtype.val).det := by
  classical
  let s := univ.erase a
  have rows : M.updateRow a (Pi.single a 1) =
      Matrix.of (s.piecewise M.row (1 : Matrix S S R).row) := by
    ext i j; by_cases eq : i = a <;>
      simp [eq, Matrix.updateRow, Function.update, s, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [adjugate_apply, rows, det_piecewise_one_eq_submatrix_det]
  let e : {i // i ≠ a} ≃ ↥s := Equiv.subtypeEquivRight (fun i => by simp [s])
  exact (det_submatrix_equiv_self e (M.submatrix (Subtype.val : ↥s → S) Subtype.val)).symm

private lemma base_removed (w : E → R) (a : E) :
    let M := zeroShift G w; let t (i : Rem a) := G.tgt i.val
    let W := (outgoingMatrix G w).submatrix id (Subtype.val : Rem a → E)
    (diagonal (mass G w) - W * select t).det = w a * M.adjugate (G.src a) (G.src a) := by
  intro M t W
  have split (i j : V) : ((outgoingMatrix G w) * select (R := R) G.tgt) i j =
      (if G.src a = i then w a else 0) * (if G.tgt a = j then 1 else 0) +
      (W * select (R := R) t) i j := by
    let s := univ.erase a; let e : Rem a ≃ ↥s := Equiv.subtypeEquivRight (fun i => by simp [s])
    let val (k : E) := outgoingMatrix G w i k * (select (R := R) G.tgt k j)
    have re : (∑ k : Rem a, val k.val) = ∑ k ∈ s, val k :=
      (e.sum_comp (fun k : s => val k.val)).trans (sum_coe_sort s val)
    change ∑ k, val k = val a + ∑ k : Rem a, val k.val
    rw [re]; exact (add_sum_erase _ _ (mem_univ a)).symm
  have form : diagonal (mass G w) - W * select t =
      M.updateRow (G.src a) (M (G.src a) + w a • basisRow (G.tgt a)) := by
    ext i j
    have base : M i j = diagonal (mass G w) i j -
        (outgoingMatrix G w * select (R := R) G.tgt) i j := by
      change (shifted G w _) i j = _; rw [base_shift]; simp
    by_cases eq : i = G.src a
    · subst i; rw [Matrix.updateRow_self, Pi.add_apply, base, split]
      simp [basisRow, Pi.single_apply, eq_comm]; ring
    · rw [Matrix.updateRow_ne eq, base, split]; simp [Ne.symm eq]
  rw [form, det_updateRow_add, det_updateRow_smul, updateRow_eq_self,
    zero_det M (G.src a) (sum_zero_row G w), zero_add]
  exact congrArg (w a * ·) ((adjugate_apply M _ _).symm.trans (adj_same G w _ _))

/-- **Levine's fixed-edge-root formula.** Delete the intended line root $a$ from the
incoming arc fibers and suppose every fiber still has a representative. The line-graph
tree weight at $a$ is $w_a$ times the base tree weight at its **source**, times the product
of outgoing weight sums with exponents one less than the remaining fiber sizes. Thus the
exponent is $d^-(t(a))-2$ at the target and $d^-(v)-1$ elsewhere. No division by a
weight is used.

Source: Levine, [§2, Theorem 2.3, pp. 7–8](https://arxiv.org/pdf/0906.2809v2#page=7), with base
root $s(a)$ and the exponent reduced at $t(a)$, written without division. -/
public theorem rooted_levine (a : E)
    (onto : Function.Surjective (fun e : {i // i ≠ a} => G.tgt e.val))
    (w : E → R) :
    forestWeight (line G) (w ∘ (line G).tgt) (fun e => if e = a then 1 else 0) 1 =
    w a * forestWeight G w (fun v => if v = G.src a then 1 else 0) 1 *
      ∏ v, mass G w v ^ ((univ.filter (fun e : {i // i ≠ a} => G.tgt e.val = v)).card - 1) := by
  classical
  let t (e : Rem a) := G.tgt e.val
  let W := (outgoingMatrix G w).submatrix id (Subtype.val : Rem a → E)
  have matrix : (zeroShift (line G) (w ∘ (line G).tgt)).submatrix
        (Subtype.val : Rem a → E) Subtype.val =
      diagonal (mass G w ∘ t) - select t * W := by
    have fact := line_shift G w (fun _ => 0)
    ext i j; change (shifted (line G) _ (fun _ => 0)) i.val j.val = _
    have eq := congrFun (congrFun fact i.val) j.val
    refine eq.trans ?_; rw [Matrix.sub_apply, Matrix.sub_apply, pick, pick]
    simp [diagonal_apply, t, W, Subtype.ext_iff]
  choose s right using onto
  rw [rooted_cofactor, minor_root, matrix, det_lift _ s right, rooted_cofactor, base_removed]
  congr 1; exact product_others t s right (mass G w)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma test_at_order (p : Choice G) : Terminates G p ↔
    ∀ v, (p ((follow G p)^[Fintype.card V] v)).isNone := by
  classical
  constructor
  · intro good v; have reaches : ∃ n : ℕ, (p ((follow G p)^[n] v)).isNone := good v
    let n := Nat.find reaches; let walk := follow G p
    have hit : (p (walk^[n] v)).isNone = true := Nat.find_spec reaches
    have inj : Function.Injective (fun i : Fin (n + 1) => walk^[i.val] v) := by
      intro i j eq; apply Fin.ext
      have no (i j : ℕ) (lt : i < j) (le : j ≤ n) (same : walk^[i] v = walk^[j] v) : False := by
        have e := congrArg (walk^[n - j]) same
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          Nat.sub_add_cancel le] at e
        exact Nat.find_min reaches (show n - j + i < n by omega) (by
          change (p (walk^[n - j + i] v)).isNone = true; rwa [e])
      rcases lt_trichotomy i.val j.val with lt | same | gt
      · exact (no _ _ lt (by omega) eq).elim
      · exact same
      · exact (no _ _ gt (by omega) eq.symm).elim
    have bound := Fintype.card_le_of_injective _ inj; simp only [Fintype.card_fin] at bound
    have fixed : walk (walk^[n] v) = walk^[n] v := by
      change (p (walk^[n] v)).elim _ _ = _; rw [Option.isNone_iff_eq_none.mp hit]; rfl
    have stay (k : ℕ) : walk^[k] (walk^[n] v) = walk^[n] v := Function.IsFixedPt.iterate fixed k
    have eq : Fintype.card V = (Fintype.card V - n) + n := by omega
    change (p (walk^[Fintype.card V] v)).isNone = true
    rw [eq, Function.iterate_add_apply, stay]; exact hit
  · intro ok v; exact ⟨_, ok v⟩

/-- **Finite enumeration of weighted directed forests.** Try all choices of an outgoing
arc or a root at every vertex. After $|V|$ successor steps, every walk in a forest is at
a root; any cycle containing an arc fails that test. Sum only choices passing the test
with the requested root count. This direct enumeration is for small graphs.

Source: Chebotarev and Shamis, [Theorem 3, p. 4, and Appendix, Lemmas 3–4, p.
7](https://arxiv.org/pdf/math/0602575v2#page=7), identify prescribed-root principal minors and
the coefficient for exactly $k$ roots. Their forests diverge from the roots; reversing each arc
gives the convention here. The bounded finite enumeration is given here. -/
@[expose] public def enumerateForests (w : E → R) (u : V → R) (k : ℕ) : R :=
  ∑ p : Choice G, if (∀ v,
       (p ((fun i => (p i).elim i (fun e => G.tgt e.val))^[Fintype.card V] v)).isNone = true) ∧
      (roots G p).card = k then ∏ i, (p i).elim (u i) (fun e => w e.val) else 0

omit [DecidableEq E] in
/-- **Correctness of finite forest enumeration.** The executable sum agrees with the
root-count coefficient of the weighted directed forest enumerator.

Source: Chebotarev and Shamis, [Theorem 3, p. 4, and Appendix, Lemmas 3–4, p.
7](https://arxiv.org/pdf/math/0602575v2#page=7), identify prescribed-root principal minors and
the coefficient for exactly $k$ roots. Their forests diverge from the roots; reversing each arc
gives the convention here. The finite step bound here makes the coefficient computable. -/
public theorem enumerate_spec (w : E → R) (u : V → R) (k : ℕ) :
    enumerateForests G w u k = forestWeight G w u k := by
  classical
  unfold enumerateForests forestWeight; apply sum_congr rfl; intro p _
  simp only [test_at_order G p]; rfl

end MetaMathlibExt.LabeledDigraph.LineTrees
