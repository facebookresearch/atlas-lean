/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # The cutoff for recovery from principal minors

An induced cycle supplies one identifiable product of edge signs. The binary span of these
cycles determines exactly when the signs seen by the small principal minors suffice.
-/

public noncomputable section
namespace Matrix.CycleCutoff
open Matrix Finset SimpleGraph Function
open scoped Matrix BigOperators

variable {V : Type*} [DecidableEq V]

private abbrev Bit := ZMod 2

private abbrev Edges (V : Type*) := Sym2 V → Bit

private def inc {r : ℕ} (v : Fin r → V) : Edges V :=
  ∑ i, Pi.single s(v i, v (finRotate r i)) 1

private abbrev steps {r : ℕ} (G : SimpleGraph V) (v : Fin r → V) :=
  ∀ i, G.Adj (v i) (v (finRotate r i))

private abbrev induced {r : ℕ} (G : SimpleGraph V) (v : Fin r → V) :=
  ∀ i j, G.Adj (v i) (v j) → j = finRotate r i ∨ i = finRotate r j

/-- **Cycle-space cutoff condition.** In the binary edge-coordinate space, the incidence
vectors of induced cycles of length at most $\ell$ span the entire cycle space of $G$.
A cycle is listed in cyclic order without repeated vertices and has at least three vertices.
Edge coordinates are indexed by unordered pairs; every vector used here is zero off the
support edges. In a forest both spans are zero.

Source: J. Urschel, V.-E. Brunel, A. Moitra and P. Rigollet, *Learning Determinantal Point
Processes with Moments and Cycles*, [arXiv:1703.00539v1](https://arxiv.org/pdf/1703.00539v1) (2017),
§2.2, Definition 1 and Proposition 1, p. 4. The span condition agrees with the numerical
cutoff criterion for $\ell\ge3$, the range of Proposition 1. Definition 1 assigns sparsity
$2$ to a forest, while its two zero spaces agree at every cutoff. -/
@[expose] def ShortCyclesSpan (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  let cycles (short : Bool) : Set (Sym2 V → ZMod 2) := {c | ∃ (r : ℕ) (v : Fin r ↪ V),
    3 ≤ r ∧ (∀ i, G.Adj (v i) (v (finRotate r i))) ∧
    (short = true → r ≤ ℓ ∧ ∀ i j, G.Adj (v i) (v j) → j = finRotate r i ∨ i = finRotate r j) ∧
    c = ∑ i, Pi.single s(v i, v (finRotate r i)) 1}
  Submodule.span (ZMod 2) (cycles true) = Submodule.span (ZMod 2) (cycles false)

private abbrev gen (G : SimpleGraph V) (ℓ : ℕ) (short : Bool) : Set (Edges V) :=
  {c | ∃ (r : ℕ) (v : Fin r ↪ V), 3 ≤ r ∧ steps G v ∧
    (short = true → r ≤ ℓ ∧ induced G v) ∧ c = inc v}

private abbrev space (G : SimpleGraph V) (ℓ : ℕ) (short : Bool) := Submodule.span Bit
  (gen G ℓ short)

private def dot [Fintype V] (h : Edges V) : Edges V →ₗ[Bit] Bit where
  toFun c := ∑ e, c e * h e
  map_add' f g := by simp [add_mul, sum_add_distrib]
  map_smul' t f := by simp [mul_assoc, mul_sum]

private lemma dot_inc [Fintype V] (h : Edges V) {r} (v : Fin r → V) :
    dot h (inc v) = ∑ i, h s(v i, v (finRotate r i)) := by
  simp [inc, map_sum, dot, Pi.single_apply, ite_mul]

private def phase (b : Bit) : ℝ := if b = 0 then 1 else -1

private lemma phase_add (b c : Bit) : phase (b + c) = phase b * phase c := by
  have cases2 : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
  rcases cases2 b with rfl | rfl <;> rcases cases2 c with rfl | rfl <;>
    norm_num [phase, ZModModule.add_self, show (1 : Bit) ≠ 0 by decide]; decide

private lemma phase_sq (b : Bit) : phase b ^ 2 = 1 := by unfold phase; split_ifs <;> norm_num

private lemma phase_eq (b : Bit) : phase b = 1 ↔ b = 0 := by
  by_cases h : b = 0 <;> norm_num [phase, h]

private lemma phase_sum {α} (s : Finset α) (f : α → Bit) : phase (∑ i ∈ s, f i) = ∏ i ∈ s,
  phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]

section GraphPaths
omit [DecidableEq V]

-- A finite chain of adjacent vertices, with its binary sum of edge labels.

private structure Chain (G : SimpleGraph V) (h : Sym2 V → Bit) (u v : V) (n : ℕ) (z : Bit) :
  Prop where
  exists_chain : ∃ q : ℕ → V, q 0 = u ∧ q n = v ∧ (∀ i < n, G.Adj (q i) (q (i + 1))) ∧
    ∑ i ∈ range n, h s(q i, q (i + 1)) = z

private lemma nil_chain (G : SimpleGraph V) (h : Sym2 V → Bit) (v : V) : Chain G h v v 0 0 :=
  ⟨fun _ ↦ v, rfl, rfl, by simp, by simp⟩

private lemma one_chain {G : SimpleGraph V} (h : Sym2 V → Bit) {u v} (a : G.Adj u v) :
    Chain G h u v 1 (h s(u, v)) := by
  refine ⟨fun i ↦ if i = 0 then u else v, by simp, by simp, ?_, by simp⟩
  intro i hi; have e : i = 0 := by omega
  simpa [e] using a

private lemma join {G : SimpleGraph V} {h : Sym2 V → Bit} {a b c n m s t}
    (P : Chain G h a b n s) (Q : Chain G h b c m t) : Chain G h a c (n + m) (s + t) := by
  obtain ⟨f, fa, fb, adj, fs⟩ := P.exists_chain; obtain ⟨g, gb, gc, adj', gs⟩ := Q.exists_chain
  let r (i : ℕ) := if i < n then f i else g (i - n)
  have left (i) (le : i ≤ n) : r i = f i := by rcases le.lt_or_eq with lt | rfl <;> simp_all [r]
  have right (i : ℕ) : r (n + i) = g i := by simp [r]
  refine ⟨r, (left _ (Nat.zero_le _)).trans fa, (right _).trans gc, ?_, ?_⟩
  · intro i hi; by_cases p : i < n
    · rw [left i p.le, left (i + 1) p]; exact adj i p
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
      simpa only [Nat.add_assoc, right] using adj' j (by omega)
  · rw [sum_range_add]; congr 1
    · refine (sum_congr rfl ?_).trans fs; intro i hi
      rw [left i (mem_range.mp hi).le, left (i + 1) (mem_range.mp hi)]
    · simpa only [Nat.add_assoc, right] using gs

private lemma segment {G : SimpleGraph V} (h : Sym2 V → Bit) (q : ℕ → V) (n : ℕ)
    (adj : ∀ i < n, G.Adj (q i) (q (i + 1))) (a b : ℕ) (le : a ≤ b) (bound : b ≤ n) :
    Chain G h (q a) (q b) (b - a) ((∑ i ∈ range b, h s(q i, q (i + 1))) - ∑ i ∈ range a, h s(q i,
      q (i + 1))) := by
  refine ⟨fun i ↦ q (a + i), by simp, by simp [Nat.add_sub_of_le le], fun i hi ↦ adj _ (by omega),
    ?_⟩
  have e := sum_range_add (fun i ↦ h s(q i, q (i + 1))) a (b - a)
  rw [Nat.add_sub_of_le le] at e; rw [e, add_sub_cancel_left]; rfl

private lemma next_eq {n} (i : Fin n) : (finRotate n i).val =
  if i.val + 1 < n then i.val + 1 else 0 := by
  have := i.neZero; rw [finRotate_apply, Fin.val_add]; change (i.val + (1%n))%n = _
  rw [Nat.add_mod_mod]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

private lemma wrap_step {r} (q : ℕ → V) (closed : q r = q 0) (i : Fin r) :
    q (finRotate r i).val = q (i.val + 1) := by
  rw [next_eq]; split_ifs with h
  · rfl
  · rw [show i.val + 1 = r by omega, closed]

-- In a shortest closed chain with a nonzero sign sum, removing a repeat, or closing
-- either half of a chord by the chord itself, would give a shorter such chain.

private lemma obstruction {G : SimpleGraph V} {h : Sym2 V → Bit}
    (bad : ∃ n, ∃ u z, Chain G h u u n z ∧ z ≠ 0) :
    ∃ (r : ℕ) (v : Fin r ↪ V), 3 ≤ r ∧ steps G v ∧ induced G v ∧
      (∑ i, h s(v i, v (finRotate r i))) ≠ 0 := by
  classical
  let r := Nat.find bad
  obtain ⟨u, z, P, nz⟩ := Nat.find_spec bad
  change Chain G h u u r z at P
  have small {s} (lt : s < r) {a t} (Q : Chain G h a a s t) : t = 0 := by
    by_contra hn; exact (Nat.find_min bad lt) ⟨a, t, Q, hn⟩
  obtain ⟨q, start, finish, adj, total⟩ := P.exists_chain
  have closed := finish.trans start.symm
  let pref (k : ℕ) := ∑ i ∈ range k, h s(q i, q (i + 1))
  have cut (i j : Fin r) (ij : i < j) {k : ℕ} {t : Bit}
      (fw : Chain G h (q i.val) (q j.val) k t) (bw : Chain G h (q j.val) (q i.val) k t)
      (k1 : k < j.val - i.val) (k2 : k < r - (j.val - i.val)) : False := by
    have P₁ := segment h q r adj 0 i.val (Nat.zero_le _) i.isLt.le
    have P₂ := segment h q r adj i.val j.val ij.le j.isLt.le
    have P₃ := segment h q r adj j.val r j.isLt.le le_rfl
    rw [closed] at P₃
    have h1 := small (by omega : (j.val - i.val) + k < r) (join P₂ bw)
    have h2 := small (by omega : (i.val - 0 + k) + (r - j.val) < r) (join (join P₁ fw) P₃)
    change pref j.val - pref i.val + t = 0 at h1
    change pref i.val - pref 0 + t + (pref r - pref j.val) = 0 at h2
    have p0 : pref 0 = 0 := by simp [pref]
    rw [p0, sub_zero] at h2
    have tt := ZModModule.add_self t
    apply nz; rw [← total]; change pref r = 0; linear_combination h1 + h2 - tt
  have distinct (i j : Fin r) (ij : i < j) : q i.val ≠ q j.val := by
    intro e; apply cut i j ij (t := 0) (k := 0)
    · rw [e]; apply nil_chain
    · rw [e]; apply nil_chain
    · omega
    · omega
  have inj : Function.Injective (fun i : Fin r ↦ q i.val) := by
    intro i j e; rcases lt_trichotomy i j with h | h | h
    · exact (distinct i j h e).elim
    · exact h
    · exact (distinct j i h e.symm).elim
  have pos : 3 ≤ r := by
    by_contra! lt; interval_cases r
    · simp at total; exact nz total.symm
    · exact (adj 0 (by decide)).ne closed.symm
    · simp [sum_range_succ, closed, show s(q 1, q 0) = s(q 0, q 1) from Sym2.eq_swap,
        ZModModule.add_self] at total; exact nz total.symm
  let v : Fin r ↪ V := ⟨fun i ↦ q i.val, inj⟩
  have forward (i j : Fin r) (ij : i < j) (a : G.Adj (v i) (v j)) :
      j = finRotate r i ∨ i = finRotate r j := by
    by_contra! contra
    have flip : s(v j, v i) = s(v i, v j) := Sym2.eq_swap
    have back : Chain G h (v j) (v i) 1 (h s(v i, v j)) := by
      simpa only [flip] using one_chain h a.symm
    apply cut i j ij (one_chain h a) back
    · by_contra! le; apply contra.1; apply Fin.ext; rw [next_eq]
      simp [show i.val + 1 = j.val by omega]
    · by_contra! le; apply contra.2; apply Fin.ext; rw [next_eq]
      simp [show j.val + 1 = r by omega, show i.val = 0 by omega]
  refine ⟨r, v, pos, fun i ↦ ?_, ?_, ?_⟩
  · change G.Adj (q i.val) (q (finRotate r i).val); rw [wrap_step q closed]; exact adj _ i.isLt
  · intro i j a; rcases lt_trichotomy i j with lt | eq | gt
    · exact forward i j lt a
    · subst j; exact (a.ne rfl).elim
    · exact (forward j i gt a.symm).symm
  · change (∑ i : Fin r, h s(q i.val, q (finRotate r i).val)) ≠ 0
    simp_rw [wrap_step q closed]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ h s(q i, q (i + 1))),
      total]; exact nz

private lemma walk_chains {G : SimpleGraph V} (h : Sym2 V → Bit) {a b : V} (P : G.Walk a b) :
    ∃ n t, Chain G h a b n t ∧ Chain G h b a n t := by
  induction P with
  | nil => exact ⟨0, 0, nil_chain .., nil_chain ..⟩
  | @cons a b c edge P ih =>
    obtain ⟨n, t, fw, bw⟩ := ih
    refine ⟨1 + n, h s(a, b) + t, join (one_chain h edge) fw, ?_⟩
    simpa only [show s(b, a) = s(a, b) from Sym2.eq_swap, add_comm n 1, add_comm t] using
      join bw (one_chain h edge.symm)

-- Choose paths from a representative of each component. If every induced cycle is
-- balanced, every closed walk is balanced by the shortest-obstruction lemma.

private lemma vertex_bits {G : SimpleGraph V} (h : Sym2 V → Bit)
    (balanced : ∀ r (v : Fin r ↪ V), 3 ≤ r → steps G v → induced G v →
      (∑ i, h s(v i, v (finRotate r i))) = 0) :
    ∃ d : V → Bit, ∀ i j, G.Adj i j → h s(i, j) = d i + d j := by
  classical
  have closed {u n z} (p : Chain G h u u n z) : z = 0 := by
    by_contra bad; obtain ⟨r, v, hr, ed, ch, ne⟩ := obstruction ⟨n, u, z, p, bad⟩
    exact ne (balanced _ _ hr ed ch)
  let root (c : G.ConnectedComponent) := c.exists_rep.choose
  have paths (v : V) := (ConnectedComponent.exact
    ((G.connectedComponentMk v).exists_rep.choose_spec)).some
  have choice (v : V) : ∃ n t, Chain G h (root (G.connectedComponentMk v)) v n t ∧
      Chain G h v (root (G.connectedComponentMk v)) n t := walk_chains h (paths v)
  choose len d fw bw using choice
  refine ⟨d, ?_⟩; intro u v edge
  have ev := bw v; rw [← ConnectedComponent.connectedComponentMk_eq_of_adj edge] at ev
  have hz := closed (join (join (fw u) (one_chain h edge)) ev)
  linear_combination hz - ZModModule.add_self (d u) - ZModModule.add_self (d v)

end GraphPaths

private abbrev rot (r : ℕ) := finRotate r

private lemma next_ne {r} (hr : 3 ≤ r) (i : Fin r) : rot r i ≠ i := by
  intro e; have v := congrArg Fin.val e; rw [next_eq] at v; split_ifs at v <;> omega

private lemma next2_ne {r} (hr : 3 ≤ r) (i : Fin r) : rot r (rot r i) ≠ i := by
  intro e; have v := congrArg Fin.val e; simp only [rot, next_eq] at v; split_ifs at v <;> omega

private lemma propagate {r} (P : Fin r → Prop) (step : ∀ i,
  P i → P (rot r i)) (i : Fin r) (hi : P i) : ∀ j, P j := by
  have := i.neZero
  have iter (n : ℕ) : P ((finRotate r)^[n] i) := by
    induction n with
    | zero => exact hi
    | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
  intro j; have h := iter (j - i).val; rw [← finCycle_eq_finRotate_iterate, finCycle_apply] at h
  simpa using h

private abbrev allowed {r} (σ : Equiv.Perm (Fin r)) :=
  ∀ i, σ i = i ∨ σ i = rot r i ∨ rot r (σ i) = i

private lemma orient {r} (hr : 3 ≤ r) (σ : Equiv.Perm (Fin r)) (ok : allowed σ) (i : Fin r)
    (hi : σ i = rot r i) (back : σ (rot r i) ≠ i) : σ = rot r := by
  let P (i : Fin r) := σ i = rot r i ∧ σ (rot r i) ≠ i
  apply Equiv.ext; intro j
  suffices ∀ j, P j from (this j).1
  apply propagate P _ i ⟨hi, back⟩
  intro t ht; obtain ⟨a, b⟩ := ht
  have go : σ (rot r t) = rot r (rot r t) := by
    rcases ok (rot r t) with eq | eq | eq
    · exact ((next_ne hr t) (σ.injective (eq.trans a.symm))).elim
    · exact eq
    · exact (b ((rot r).injective eq)).elim
  refine ⟨go, ?_⟩; intro rev; exact next2_ne hr t (σ.injective (rev.trans a.symm))

private lemma classify {r} (hr : 3 ≤ r) (σ : Equiv.Perm (Fin r)) (ok : allowed σ)
    (f : σ ≠ rot r) (b : σ ≠ (rot r).symm) : ∀ i, σ (σ i) = i := by
  intro i; by_contra h
  rcases ok i with hi | hi | hi
  · exact h (by rw [hi, hi])
  · exact f (orient hr σ ok i hi (hi ▸ h))
  · have inv : allowed σ.symm := by
      intro j; rcases ok (σ.symm j) with e | e | e <;> rw [σ.apply_symm_apply] at e
      · exact Or.inl e.symm
      · exact Or.inr (Or.inr e.symm)
      · exact Or.inr (Or.inl e.symm)
    have eq : σ.symm (σ i) = rot r (σ i) := by rw [σ.symm_apply_apply, hi]
    have no : σ.symm (rot r (σ i)) ≠ σ i := by
      rw [hi]; intro e; exact h ((congrArg σ e).symm.trans (σ.apply_symm_apply i))
    exact b (by have := congrArg Equiv.symm (orient hr σ.symm inv (σ i) eq no); exact this)

private def twist {α} [DecidableEq α] (A : Matrix α α ℝ) (h : Sym2 α → Bit) : Matrix α α ℝ :=
  of fun i j ↦ (if i = j then 1 else phase (h s(i, j))) * A i j

private lemma twist_sym {α} [DecidableEq α] {A : Matrix α α ℝ} (hs : A.IsSymm) (h) :
  (twist A h).IsSymm := by
  ext i j; simp [twist, hs.apply i j, eq_comm (a:=i) (b:=j), show s(j, i) = s(i,
    j) from Sym2.eq_swap]

private lemma twist_invol {r} (A : Matrix (Fin r) (Fin r) ℝ) (h) (σ : Equiv.Perm (Fin r))
    (inv : ∀ i, σ (σ i) = i) : (∏ i, twist A h (σ i) i) = ∏ i, A (σ i) i := by
  let d (i : Fin r) : Bit := if i < σ i then h s(i, σ i) else 0
  have eq (i) : twist A h (σ i) i = phase (d (σ i) + d i) * A (σ i) i := by
    rcases lt_trichotomy i (σ i) with lt|same|gt
    · simp [twist, d, inv, lt, lt.not_gt, lt.ne', show s(i, σ i) = s(σ i, i) from Sym2.eq_swap]
    · simp [twist, d, same.symm, phase]
    · simp [twist, d, inv, gt, gt.not_gt, gt.ne]
  simp_rw [eq]; rw [prod_mul_distrib, ← phase_sum, sum_add_distrib, Equiv.sum_comp σ d,
    ZModModule.add_self]; simp [phase]

private abbrev entryProd {r} (A : Matrix (Fin r) (Fin r) ℝ) (σ : Equiv.Perm (Fin r)) := ∏ i,
  A (σ i) i

private lemma rev_prod {r} (A : Matrix (Fin r) (Fin r) ℝ) (sym : A.IsSymm) (σ : Equiv.Perm
  (Fin r)) :
    entryProd A σ.symm = entryProd A σ := by
  rw [entryProd, ← Equiv.prod_comp σ (fun i ↦ A (σ.symm i) i)]; apply prod_congr rfl; intro i _
  simpa using (sym.apply i (σ i)).symm

-- On a chordless cycle all supported terms other than the two full orientations are
-- involutions. The two exceptional terms have identical signs and products.

private lemma induced_minor {r} (hr : 3 ≤ r) (A : Matrix (Fin r) (Fin r) ℝ) (sym : A.IsSymm)
    (h : Sym2 (Fin r) → Bit) (edges : ∀ i, A (rot r i) i ≠ 0)
    (chord : ∀ i j, i ≠ j → A j i ≠ 0 → j = rot r i ∨ rot r j = i)
    (detEq : (twist A h).det = A.det) : (∑ i, h s(i, rot r i)) = 0 := by
  classical
  let B := twist A h; let ρ := rot r
  let T (M : Matrix (Fin r) (Fin r) ℝ) (σ : Equiv.Perm (Fin r)) : ℝ :=
    ((σ.sign : ℤ) : ℝ) * entryProd M σ
  let δ (σ) := T B σ - T A σ
  have sum : ∑ σ, δ σ = 0 := by
    rw [show (∑ σ, δ σ) = B.det - A.det by simp only [det_apply', δ, T, entryProd,
      sum_sub_distrib]]; exact sub_eq_zero.mpr detEq
  have rev (M : Matrix (Fin r) (Fin r) ℝ) (hm : M.IsSymm) : T M ρ.symm = T M ρ := by
    simp only [T, Equiv.Perm.sign_symm, rev_prod M hm]
  have same : δ ρ.symm = δ ρ := by unfold δ; rw [rev A sym, rev B (twist_sym sym h)]
  have neq : ρ ≠ ρ.symm := by
    have : NeZero r := ⟨by omega⟩; intro e; apply next2_ne hr (0 : Fin r)
    exact (congrArg (fun φ : Equiv.Perm (Fin r) ↦ φ (ρ 0)) e).trans (ρ.symm_apply_apply _)
  have rest (σ) (f : σ ≠ ρ) (b : σ ≠ ρ.symm) : δ σ = 0 := by
    by_cases ok : allowed σ
    · simp [δ, T, B, entryProd, twist_invol A h σ (classify hr σ ok f b)]
    · have nz : ∃ i, A (σ i) i = 0 := by
        by_contra! all; apply ok; intro i; rcases eq_or_ne (σ i) i with e|e
        · exact Or.inl e
        · exact Or.inr (chord i (σ i) e.symm (all i))
      obtain ⟨i, zero⟩ := nz
      have za : entryProd A σ = 0 := prod_eq_zero (mem_univ i) zero
      have zb : entryProd B σ = 0 := prod_eq_zero (mem_univ i) (by simp [B, twist, zero])
      simp [δ, T, za, zb]
  have form (σ) : δ σ = (if σ = ρ then δ ρ else 0) + (if σ = ρ.symm then δ ρ else 0) := by
    by_cases f : σ = ρ; · subst σ; simp [neq]
    by_cases b : σ = ρ.symm; · subst σ; simp [neq.symm, same]
    simp [f, b, rest σ f b]
  rw [sum_congr rfl (fun σ _ ↦ form σ)] at sum
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at sum
  have zero : T B ρ = T A ρ := sub_eq_zero.mp (by change δ ρ = 0; linarith only [sum])
  have prod : entryProd B ρ = entryProd A ρ := mul_left_cancel₀ (by exact_mod_cast ρ.sign.ne_zero :
    ((ρ.sign:ℤ): ℝ) ≠ 0) zero
  have eq (i) : B (ρ i) i = phase (h s(i, ρ i)) * A (ρ i) i := by
    simp only [B, twist, of_apply, ite_eq_right (show ρ i ≠ i from next_ne hr i), show s(ρ i,
      i) = s(i, ρ i) from Sym2.eq_swap]
  change (∏ i, B (ρ i) i) = _ at prod; simp_rw [eq] at prod
  rw [prod_mul_distrib, ← phase_sum] at prod
  apply (phase_eq _).mp; exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ ↦ edges i)
    (prod.trans (one_mul _).symm)

private abbrev support (A : Matrix V V ℝ) := SimpleGraph.fromRel (fun i j ↦ A i j ≠ 0)

omit [DecidableEq V] in
private lemma support_adj {A : Matrix V V ℝ} (hs : A.IsSymm) (i j : V) :
    (support A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
  simp only [support, SimpleGraph.fromRel_adj, hs.apply i j, or_self]

private abbrev principal (A : Matrix V V ℝ) (S : Finset V) :=
  (A.submatrix (Subtype.val : S → V) Subtype.val).det

private abbrev agrees (A B : Matrix V V ℝ) (k : ℕ) := ∀ S : Finset V,
  S.card ≤ k → principal A S = principal B S

private abbrev similar [Fintype V] (A B : Matrix V V ℝ) :=
  ∃ d : V → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧ B = diagonal d * A * diagonal d

private lemma restrict_eq {r k} {A B : Matrix V V ℝ} (agree : agrees A B k) (v : Fin r ↪ V)
    (bound : r ≤ k) : (A.submatrix v v).det = (B.submatrix v v).det := by
  let S := univ.map v
  let e := Equiv.ofBijective (fun i : Fin r ↦ (⟨v i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩ : S))
    (show Function.Bijective _ from ⟨fun _ _ eq ↦ v.injective (congrArg Subtype.val eq), by
      rintro ⟨j, hj⟩; obtain ⟨i, _, rfl⟩ := mem_map.mp hj; exact ⟨i, rfl⟩⟩)
  have eq (M : Matrix V V ℝ) : (M.submatrix v v).det = principal M S :=
    det_submatrix_equiv_self e (M.submatrix (Subtype.val : S → V) Subtype.val)
  exact (eq A).trans ((agree S (by simpa [S] using bound)).trans (eq B).symm)

private lemma sign_encoding {A B : Matrix V V ℝ} (a : A.IsSymm) (b : B.IsSymm) {k}
    (hk : 3 ≤ k) (agree : agrees A B k) : ∃ h : Edges V, B = twist A h := by
  have diag (i) : A i i = B i i := by
    let v : Fin 1 ↪ V := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim ..⟩
    have e := restrict_eq agree v (by omega); rw [det_fin_one, det_fin_one] at e; exact e
  have sqs {i j} (ne : i ≠ j) : A i j ^ 2 = B i j ^ 2 := by
    let v : Fin 2 ↪ V := ⟨![i, j], by intro x y; fin_cases x <;> fin_cases y <;> simp [ne,
      Ne.symm ne]⟩
    have h := restrict_eq agree v (by omega); simp only [det_fin_two, submatrix_apply] at h
    change A i i * A j j - A i j * A j i = B i i * B j j - B i j * B j i at h
    rw [diag, diag, a.apply i j, b.apply i j] at h; nlinarith
  let h := Sym2.lift ⟨fun i j ↦ if B i j = A i j then (0:Bit) else 1,
    fun i j ↦ by dsimp only; rw [a.apply i j, b.apply i j]⟩
  refine ⟨h, ?_⟩; ext i j; by_cases eq : i = j
  · subst j; simp [twist, diag]
  · have rel := sq_eq_sq_iff_eq_or_eq_neg.mp (sqs eq)
    rcases eq_or_ne (B i j) (A i j) with same|diff
    · simp [twist, h, phase, same, eq]
    · have neg : A i j = -B i j := rel.resolve_left diff.symm
      simp [twist, h, phase, diff, eq, neg_eq_iff_eq_neg.mpr neg, show (1:Bit) ≠ 0 by decide]

private lemma twist_restrict {α} [DecidableEq α] (A : Matrix V V ℝ) (h : Edges V) (v : α ↪ V) :
    (twist A h).submatrix v v = twist (A.submatrix v v) (h ∘ Sym2.map v) := by
  ext i j; simp [twist, submatrix_apply, v.injective.eq_iff]

-- A chordless cycle of the support graph gives a principal block whose determinant
-- detects its sign product. The hypothesis compares exactly this block.

private lemma induced_sign [Fintype V] {A : Matrix V V ℝ} (hs : A.IsSymm) (h : Edges V) {ℓ}
    (agree : agrees A (twist A h) ℓ) {r} (v : Fin r ↪ V) (hr : 3 ≤ r) (len : r ≤ ℓ)
    (edge : steps (support A) v) (ch : induced (support A) v) : dot h (inc v) =
      0 := by
  rw [dot_inc]; have eq := (restrict_eq agree v len).symm; rw [twist_restrict] at eq
  apply induced_minor hr (A.submatrix v v) (hs.submatrix _) (h ∘ Sym2.map v) _ _ eq
  · intro i; change A (v _) (v i) ≠ 0; rw [hs.apply]; exact ((support_adj hs _ _).mp (edge i)).2
  · intro i j ne nz; apply Or.imp id Eq.symm (ch i j ?_)
    apply (support_adj hs _ _).mpr
    exact ⟨v.injective.ne ne, by rw [← hs.apply (v i) (v j)]; exact nz⟩

private lemma twist_of_vertex [Fintype V] {A : Matrix V V ℝ} (hs : A.IsSymm) {h : Edges V}
    (d : V → Bit) (eq : ∀ i j, (support A).Adj i j → h s(i, j) = d i + d j) :
    twist A h = diagonal (fun i ↦ phase (d i)) * A * diagonal (fun i ↦ phase (d i)) := by
  ext i j; simp only [twist, of_apply, mul_diagonal, diagonal_mul]
  by_cases same : i = j
  · subst j; simp; nlinarith [congrArg (fun c : ℝ ↦ c * A i i) (phase_sq (d i))]
  · by_cases zero : A i j = 0
    · simp [zero]
    · rw [ite_eq_right same, eq i j ((support_adj hs i j).mpr ⟨same, zero⟩), phase_add]; ring

-- On a small vertex set every induced cycle is also induced in the whole graph.
-- Its sign sum vanishes, so there is one vertex signing for the entire principal block.

private lemma witness_local [Fintype V] {A : Matrix V V ℝ} (hs : A.IsSymm) (ℓ : ℕ) (h : Edges V)
    (kills : space (support A) ℓ true ≤ LinearMap.ker (dot h)) : agrees A (twist A h) ℓ :=
      by
  classical
  intro S card
  let v : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let M := A.submatrix v v; let sym := hs.submatrix v
  let f := h ∘ Sym2.map v
  have adj (a b : S) : (support M).Adj a b ↔ (support A).Adj (v a) (v b) := by
    simp only [support_adj sym, support_adj hs, M, submatrix_apply, v.injective.ne_iff]
  obtain ⟨d, pot⟩ := vertex_bits (G := support M) f (by
    intro r u hr e ch
    let g := u.trans v
    have len : r ≤ S.card := by simpa using Fintype.card_le_of_injective _ u.injective
    have gen' : inc g ∈ gen (support A) ℓ true := ⟨r, g, hr, fun i ↦ (adj _ _).mp (e i),
      fun _ ↦ ⟨len.trans card,
        fun i j h' ↦ ch i j ((adj _ _).mpr h')⟩, rfl⟩
    have eq := kills (Submodule.subset_span gen'); change dot h (inc g) = 0 at eq
    rw [dot_inc] at eq; exact eq)
  change M.det = ((twist A h).submatrix v v).det
  rw [twist_restrict, twist_of_vertex sym d pot, det_mul, det_mul, det_diagonal]
  have key : (∏ i, phase (d i)) ^ 2 = 1 := by simp [← prod_pow, phase_sq]
  linear_combination - (M.det) * key

-- A global vertex signing cancels around any cycle, not just the small ones.

private lemma cycle_obstruction [Fintype V] {A : Matrix V V ℝ} (hs : A.IsSymm) (h : Edges V)
    (sim : similar A (twist A h)) (ℓ : ℕ) : space (support A) ℓ false ≤ LinearMap.ker
      (dot h) := by
  obtain ⟨d, ds, eq⟩ := sim; apply Submodule.span_le.mpr; rintro c ⟨r, v, hr, edge, _, rfl⟩
  change dot h (inc v) = 0; rw [dot_inc, ← phase_eq, phase_sum]
  have e (i : Fin r) : phase (h s(v i, v (rot r i))) = d (v i) * d (v (rot r i)) := by
    have t := congrArg (fun M : Matrix V V ℝ ↦ M (v i) (v (rot r i))) eq
    have mem := (support_adj hs _ _).mp (edge i)
    apply mul_right_cancel₀ mem.2
    simpa only [twist, of_apply, ite_eq_right mem.1, mul_diagonal, diagonal_mul,
      mul_right_comm] using t
  simp_rw [e]; rw [prod_mul_distrib, Equiv.prod_comp (rot r) (fun i ↦ d (v i)), ← sq, ← prod_pow]
  exact prod_eq_one fun i _ ↦ by rcases ds (v i) with h|h <;> norm_num [h]

/-- **Cutoff for recovery up to diagonal signs from small principal minors.** For a real
symmetric matrix $A$ and $\ell\ge3$, all real symmetric $B$ agreeing with $A$ on each
principal minor of order at most $\ell$ are of the form $DAD$ with a diagonal sign matrix
$D$ if and only if the chordless cycles of length at most $\ell$ span the binary cycle
space of the off-diagonal support graph of $A$. No positive-semidefiniteness assumption
is needed. The competing minors use the same index sets, not unordered lists of values.

Source: J. Urschel, V.-E. Brunel, A. Moitra and P. Rigollet, *Learning Determinantal Point
Processes with Moments and Cycles*, [arXiv:1703.00539v1](https://arxiv.org/pdf/1703.00539v1) (2017),
p. 2 for the support graph; §2.2, Definition 1, equation (1) and Proposition 1, p. 4,
with proof on pp. 4–5. -/
theorem recovery_iff_shortCyclesSpan [Fintype V] (A : Matrix V V ℝ) (sym : A.IsSymm)
    {ℓ : ℕ} (bound : 3 ≤ ℓ) :
    (∀ B : Matrix V V ℝ, B.IsSymm → (∀ S : Finset V, S.card ≤ ℓ →
      (A.submatrix (Subtype.val : S → V) Subtype.val).det =
        (B.submatrix (Subtype.val : S → V) Subtype.val).det) →
      ∃ d : V → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧ B = diagonal d * A * diagonal d) ↔
    ShortCyclesSpan (SimpleGraph.fromRel (fun i j ↦ A i j ≠ 0)) ℓ := by
  let G := support A
  change (∀ B : Matrix V V ℝ, B.IsSymm → agrees A B ℓ → similar A B) ↔ space G ℓ true =
    space G ℓ false
  constructor
  · intro recover
    apply le_antisymm (Submodule.span_mono ?_) ?_
    · rintro c ⟨r, v, hr, e, _, rfl⟩; exact ⟨r, v, hr, e, by simp, rfl⟩
    · intro c hc; by_contra notIn
      -- A separating functional supplies an alternative signing. It is locally a
      -- vertex signing on every small block, but not globally one.
      obtain ⟨sep, ne, ann⟩ := Submodule.exists_dual_map_eq_bot_of_notMem notIn inferInstance
      let h (e : Sym2 V) := sep (Pi.single e 1)
      have form : dot h = sep := by
        apply LinearMap.ext; intro f; change (∑ e, f e * h e) = sep f
        have exp : f = ∑ e, f e • Pi.single e (1:Bit) := by
          ext e; simp [Pi.single_apply, smul_eq_mul, mul_ite]
        conv_rhs => rw [exp, map_sum]; simp [h, smul_eq_mul]
      have kills : space G ℓ true ≤ LinearMap.ker (dot h) := by
        intro z hz; rw [form]; change sep z ∈ (⊥ : Submodule Bit Bit); rw [← ann]
        exact ⟨z, hz, rfl⟩
      have sim := recover _ (twist_sym sym h) (witness_local sym ℓ h kills)
      apply ne; rw [← form]; apply cycle_obstruction sym h sim ℓ; exact hc
  · intro span B bs eq
    obtain ⟨h, rfl⟩ := sign_encoding sym bs bound eq
    have small : space G ℓ true ≤ LinearMap.ker (dot h) := by
      apply Submodule.span_le.mpr; rintro c ⟨r, v, hr, edge, cond, rfl⟩
      obtain ⟨len, ch⟩ := cond rfl
      exact induced_sign sym h eq v hr len edge ch
    obtain ⟨d, pot⟩ := vertex_bits (G := G) h (by
      intro r v hr edge ch; have mem : inc v ∈ gen G ℓ false := ⟨r, v, hr, edge, by simp, rfl⟩
      have m : inc v ∈ space G ℓ true := by rw [span]; exact Submodule.subset_span mem
      have z := small m; change dot h (inc v) = 0 at z; rwa [dot_inc] at z)
    exact ⟨fun i ↦ phase (d i), fun i ↦ by by_cases t : d i = 0 <;> simp [phase, t],
      twist_of_vertex sym d pot⟩

end Matrix.CycleCutoff
