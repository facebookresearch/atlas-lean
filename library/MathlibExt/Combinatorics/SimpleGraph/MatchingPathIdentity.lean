/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.HeilmannLieb
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.Ring

/-!
# The Heilmann–Lieb path identity

The two-vertex deletion difference of matching polynomials is a sum of squares, one per
simple path between its marked vertices. Expanding the deletion recurrence at the first
vertex cancels the monomer terms and leaves exactly the first-step decomposition of paths.
-/

namespace SimpleGraph

open Finset Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable abbrev pol (s : Finset V) := (G.induce (s : Set V)).matchingPolynomial
private abbrev N (s : Finset V) (u : V) := s.filter (G.Adj u)
private abbrev Paths (s : Finset V) (u v : V) :=
  {p : G.Path u v // ∀ x ∈ p.val.support, x ∈ s}

private noncomputable def defect (s : Finset V) (u v : V) : ℤ[X] :=
  if u = v then pol G (s.erase v)^2 else
    pol G (s.erase u) * pol G (s.erase v) - pol G s * pol G ((s.erase u).erase v)

omit [Fintype V] in
private lemma expansion [Finite V] {s : Finset V} {u v : V} (hu : u ∈ s) (ne : u ≠ v) :
    defect G s u v = ∑ w ∈ N G s u, defect G (s.erase u) w v := by
  classical
  let t := s.erase u
  let d := t.erase v
  let n := N G s u
  let a := pol G t; let b := pol G d
  let f (w : V) := pol G (t.erase w)
  let g (w : V) := pol G (d.erase w)
  have e₁ : pol G s = X*a - ∑ w ∈ n, f w :=
      G.matchingPolynomial_induce_erase hu
  have e₂ : pol G (s.erase v) = X*b - ∑ w ∈ n.erase v, g w := by
    dsimp only [pol]
    rw [G.matchingPolynomial_induce_erase (mem_erase.mpr ⟨ne, hu⟩)]
    have nd : (s.erase v).filter (G.Adj u) = n.erase v := Finset.filter_erase ..
    rw [nd, Finset.erase_right_comm (s := s) (a := v) (b := u)]
  rw [defect, ite_eq_right ne, e₁, e₂]
  change a*(X*b-_) - (X*a-_)*b = _
  have piece (w : V) : defect G t w v = f w * b - (if w = v then 0 else a * g w) := by
    by_cases eq : w = v
    · subst w; simp [defect, f, b, d, pow_two]
    · simp [defect, eq, f, b, d, a, g, Finset.erase_right_comm (s := t) (a := w) (b := v)]
  change a*(X*b-_) - (X*a-_)*b = ∑ w ∈ n, defect G t w v
  simp_rw [piece]; rw [sum_sub_distrib,← sum_mul]
  have sum : (∑ w ∈ n, if w = v then 0 else a * g w) = a * ∑ w ∈ n.erase v, g w := by
    rw [mul_sum,← Finset.filter_ne' n v]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl; intro w _; by_cases eq : w = v <;> simp [eq]
  rw [sum]; ring

private abbrev Tails (s : Finset V) (u v : V) := Σ w : N G s u, Paths G (s.erase u) w.val v

private def addStep {s : Finset V} {u v : V} (hu : u ∈ s) (t : Tails G s u v) : Paths G s u v := by
  rcases t with ⟨w, p⟩; have h := (mem_filter.mp w.prop).2
  refine ⟨⟨.cons h p.val.val,(Walk.cons_isPath_iff ..).mpr ⟨p.val.prop, fun hm => ?_⟩⟩, ?_⟩
  · exact (mem_erase.mp (p.prop u hm)).1 rfl
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · exact mem_of_mem_erase (p.prop x hx)

omit [Fintype V] in
private lemma addStep_bij {s : Finset V} {u v : V} (hu : u ∈ s) (ne : u ≠ v) :
    Function.Bijective (addStep G (v := v) hu) := by
  constructor
  · rintro ⟨⟨w, hw⟩, ⟨⟨p, hp⟩, sp⟩⟩ ⟨⟨y, hy⟩, ⟨⟨q, hq⟩, sq⟩⟩ eq
    have e := congrArg (fun z : Paths G s u v => z.val.val) eq
    change Walk.cons _ p = Walk.cons _ q at e; cases e; rfl
  · rintro ⟨⟨p, hp⟩, sp⟩; cases p with
    | nil => exact False.elim (ne rfl)
    | @cons _ w _ h q =>
      obtain ⟨path, avoid⟩ := (Walk.cons_isPath_iff ..).mp hp
      let w' : N G s u := ⟨w, mem_filter.mpr ⟨sp w (List.mem_cons_of_mem _ q.start_mem_support), h⟩⟩
      refine ⟨⟨w', ⟨⟨q, path⟩, ?_⟩⟩, rfl⟩
      intro x hx; exact mem_erase.mpr ⟨fun e => avoid (e ▸ hx), sp _ (List.mem_cons_of_mem _ hx)⟩

private lemma paths_eq (s : Finset V) {u v : V} (hu : u ∈ s) (hv : v ∈ s) :
    defect G s u v = ∑ p : Paths G s u v, pol G (s \ p.val.val.support.toFinset)^2 := by
  classical
  induction s using Finset.strongInductionOn generalizing u v with
  | _ s ih =>
    by_cases ne : u = v
    · subst v
      let nil : Paths G s u u := ⟨⟨.nil, Walk.IsPath.nil⟩, by simpa using hu⟩
      let _ : Unique (Paths G s u u) := ⟨⟨nil⟩, fun p => Subtype.ext (Subtype.ext
        ((Walk.isPath_iff_nil.mp p.val.prop).eq_nil))⟩
      rw [Fintype.sum_unique]; change defect G s u u = pol G (s \ [u].toFinset)^2
      simp [defect, sdiff_singleton_eq_erase]
    · rw [expansion G hu ne]
      let t := s.erase u
      have small : t ⊂ s := erase_ssubset hu
      have hd (w : N G s u) := ih t small (mem_erase.mpr ⟨(mem_filter.mp w.prop).2.ne.symm,
        (mem_filter.mp w.prop).1⟩) (mem_erase.mpr ⟨Ne.symm ne, hv⟩)
      rw [← sum_coe_sort]; change (∑ w : N G s u, defect G t w.val v) = _
      simp_rw [hd]; rw [← Fintype.sum_sigma (f := fun p : Tails G s u v =>
        pol G (t \ p.2.val.val.support.toFinset)^2)]
      apply Fintype.sum_bijective (addStep G hu) (addStep_bij G hu ne); rintro ⟨w, p⟩
      change pol G ((s.erase u) \ p.val.val.support.toFinset)^2 =
        pol G (s \ (u :: p.val.val.support).toFinset)^2
      rw [List.toFinset_cons, sdiff_insert, erase_sdiff_comm]

open Classical in
/-- **Heilmann–Lieb two-vertex path identity.**
In a finite simple graph induced on a vertex set $S$, choose distinct $u, v\in S$. Write $m(T)$
for the integer matching polynomial on $T$. Then $m(S-u)m(S-v)-m(S)m(S-u-v)$ is the sum over all
simple $u$–$v$ paths inside $S$ of $m(S-V(P))^2$. Every path is oriented from $u$ to $v$ and
counted once.

Source: O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Theorem 6.3,
as specialized to the ordinary matching polynomial in C. D. Godsil,
[*Algebraic Matching Theory*, Lemma 2.4, p. 4](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_2/PDF/v2i1r8.pdf#page=4). -/
public theorem matchingPolynomial_path_identity (s : Finset V) {u v : V} (hu : u ∈ s) (hv : v ∈ s)
    (ne : u ≠ v) :
    let m (t : Finset V) := (G.induce (t : Set V)).matchingPolynomial
    m (s.erase u) * m (s.erase v) - m s * m ((s.erase u).erase v) =
      ∑ p : {p : G.Path u v // ∀ x ∈ p.val.support, x ∈ s},
        m (s \ p.val.val.support.toFinset)^2 := by
  simpa only [defect, ite_eq_right ne] using paths_eq G s hu hv


omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma poly_empty : pol G ∅ = 1 := by
  classical
  exact eq_one_of_monic_natDegree_zero (matchingPolynomial_monic _) (by
    simp [natDegree_matchingPolynomial])

omit [Fintype V] [DecidableRel G.Adj] in
/-- **Matching-polynomial derivative by vertex deletion.**
For a finite simple graph on an active vertex set $S$, differentiating the matching polynomial
gives the sum of the matching polynomials obtained by deleting each vertex of $S$ in turn.

Source: C. D. Godsil, *Algebraic Matching Theory*, [Theorem 2.1(d), p. 3](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_2/PDF/v2i1r8.pdf#page=3). -/
public theorem matchingPolynomial_induce_derivative [Finite V] (s : Finset V) :
    derivative (G.induce (s : Set V)).matchingPolynomial =
      ∑ v ∈ s, (G.induce (↑(s.erase v) : Set V)).matchingPolynomial := by
  classical
  change derivative (pol G s) = ∑ v ∈ s, pol G (s.erase v)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp [poly_empty]
    let t := s.erase u; let n := N G s u
    have recur : pol G s = X*pol G t - ∑ w ∈ n, pol G (t.erase w) :=
      G.matchingPolynomial_induce_erase hu
    have smaller : t ⊂ s := erase_ssubset hu
    have rec' (v) (hv : v ∈ t) : pol G (s.erase v) = X*pol G (t.erase v) -
        ∑ w ∈ n, if w = v then 0 else pol G ((t.erase v).erase w) := by
      have ne := (mem_erase.mp hv).1
      have he := G.matchingPolynomial_induce_erase (mem_erase.mpr ⟨Ne.symm ne, hu⟩)
      have nf : (s.erase v).filter (G.Adj u) = n.filter (· ≠ v) := by
        rw [Finset.filter_erase, Finset.filter_ne']
      rw [Finset.erase_right_comm (s := s) (a := v) (b := u), nf, sum_filter] at he
      convert he using 2; apply sum_congr rfl; intro w _; by_cases h : w = v <;> simp [h, t]
    rw [recur, map_sub, derivative_mul, derivative_X, one_mul, map_sum, ih t smaller]
    have rest (w : V) : derivative (pol G (t.erase w)) = ∑ v ∈ t,
        if w = v then 0 else pol G ((t.erase v).erase w) := by
      rw [ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset ..) smaller)]
      have f : t.erase w = t.filter (· ≠ w) := (Finset.filter_ne' t w).symm
      rw [f, sum_filter]; apply sum_congr rfl; intro v _; by_cases h : v = w <;>
        simp [h, Ne.symm,← f, Finset.erase_right_comm (s := t) (a := w) (b := v)]
    simp_rw [rest]; rw [sum_comm (s := n) (t := t)]
    conv_rhs => rw [← sum_erase_add _ _ hu]
    change _ = (∑ v ∈ t, pol G (s.erase v)) + pol G t
    rw [sum_congr rfl rec', sum_sub_distrib, ← mul_sum]; ring

private abbrev AllPaths (s : Finset V) := Σ u : s, Σ v : s, Paths G s u.val v.val

private lemma wronskian (s : Finset V) :
    (derivative (pol G s))^2 - pol G s * derivative (derivative (pol G s)) =
      ∑ p : AllPaths G s, pol G (s \ p.2.2.val.val.support.toFinset)^2 := by
  classical
  have der (t : Finset V) : derivative (pol G t) = ∑ i ∈ t, pol G (t.erase i) :=
    G.matchingPolynomial_induce_derivative t
  have at_u (u) (hu : u ∈ s) : (∑ v ∈ s, defect G s u v) =
      pol G (s.erase u)*derivative (pol G s) - pol G s * derivative (pol G (s.erase u)) := by
    rw [der, der, mul_sum, mul_sum]; rw [← sum_erase_add _ (fun v => defect G s u v) hu,
      ← sum_erase_add _ (fun v => pol G (s.erase u) * pol G (s.erase v)) hu]
    have h (v) (hv : v ∈ s.erase u) : defect G s u v = _ :=
      ite_eq_right (Ne.symm (mem_erase.mp hv).1)
    rw [sum_congr rfl h, sum_sub_distrib]; simp [defect, pow_two]; ring
  have eq : (∑ u ∈ s, ∑ v ∈ s, defect G s u v) =
      derivative (pol G s)^2 - pol G s * derivative (derivative (pol G s)) := by
    rw [sum_congr rfl at_u, sum_sub_distrib,← sum_mul,← mul_sum,← der,← map_sum,← der, pow_two]
  rw [← eq, ← sum_coe_sort]; rw [Fintype.sum_sigma]; apply sum_congr rfl; intro u _
  rw [← sum_coe_sort, Fintype.sum_sigma]; apply sum_congr rfl; intro v _
  exact paths_eq G s u.prop v.prop


omit [DecidableEq V] [DecidableRel G.Adj] in
-- Isomorphic graphs have the same matching polynomial.
private lemma matchingPolynomial_eq_of_iso {W : Type*} [Fintype W] {H : SimpleGraph W}
    (e : G ≃g H) : G.matchingPolynomial = H.matchingPolynomial := by
  classical
  rw [matchingPolynomial_eq_sum_isMatching, matchingPolynomial_eq_sum_isMatching, e.card_eq]
  refine sum_nbij' (fun M ↦ M.map e.toHom) (fun M ↦ M.map e.symm.toHom) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    simpa using hM
  · intro M hM
    simpa using hM
  · intro M _
    simp [← Subgraph.map_comp]
  · intro M _
    simp [← Subgraph.map_comp]
  · intro M _
    have hi : Function.Injective e.toHom := e.injective
    rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective hi)]

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma pol_univ : pol G univ = G.matchingPolynomial :=
  matchingPolynomial_eq_of_iso _
    { Equiv.subtypeUnivEquiv (fun x ↦ mem_coe.2 (mem_univ x)) with map_rel_iff' := Iff.rfl }

-- At a real point, the lowest nonvanishing terms of squares cannot cancel.
private lemma square_div {I : Type*} [Fintype I] (a : ℝ) (f : I → ℝ[X]) (n : ℕ)
    (h : (X - C a) ^ (2 * n) ∣ ∑ i, f i ^ 2) (i : I) : (X - C a) ^ n ∣ f i := by
  classical
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let t : ℝ[X] := X-C a
    have first : t ∣ ∑ i, f i ^ 2 := (dvd_pow_self _ (by omega : 2*(n+1) ≠ 0)).trans h
    have val := dvd_iff_isRoot.mp first
    change (∑ i, f i ^ 2).eval a = 0 at val
    simp only [eval_finsetSum, eval_pow] at val
    have all (j) : t ∣ f j := dvd_iff_isRoot.mpr
      ((sum_sq_eq_zero_iff univ (fun j => (f j).eval a)).mp val j (mem_univ _))
    choose g hg using all
    have eq : ∑ j, f j^2 = t^2 * ∑ j, g j^2 := by simp_rw [hg, mul_pow]; rw [mul_sum]
    change t^(2*(n+1)) ∣ _ at h; rw [eq, show 2*(n+1) = 2 + 2*n by omega, pow_add] at h
    have nz : t ≠ 0 := X_sub_C_ne_zero a
    have div := ih g ((mul_dvd_mul_iff_left (pow_ne_zero _ nz)).mp h)
    change t^(n+1) ∣ f i; rw [hg, pow_succ']; exact mul_dvd_mul_left _ div

private noncomputable abbrev pr (s : Finset V) := (pol G s).map (Int.castRingHom ℝ)
private noncomputable abbrev mult (a : ℝ) (s : Finset V) := (pr G s).rootMultiplicity a

omit [Fintype V] [DecidableRel G.Adj] in
/-- **Deleting a path lowers matching-root multiplicity by at most one.**
In a finite simple graph induced on $S$, remove all vertices of one simple path in $S$,
including its endpoints. At any real number the old multiplicity is at most one plus the new
one. This is a one-sided bound even when the path is long.

Source: C. D. Godsil, *Algebraic Matching Theory*, [Corollary 2.5, p. 4](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_2/PDF/v2i1r8.pdf#page=4). -/
public theorem matchingMultiplicity_delete_path [Finite V] (s : Finset V) {u v : V} (p : G.Path u v)
    (inside : ∀ w ∈ p.val.support, w ∈ s) (a : ℝ) :
    ((G.induce (s : Set V)).matchingPolynomial.map (Int.castRingHom ℝ)).rootMultiplicity a ≤
      ((G.induce (↑(s \ p.val.support.toFinset) : Set V)).matchingPolynomial.map
        (Int.castRingHom ℝ)).rootMultiplicity a + 1 := by
  classical
  let _ := Fintype.ofFinite V
  change mult G a s ≤ mult G a _ + 1
  let m := pr G s; let k := m.rootMultiplicity a; let t : ℝ[X] := X-C a
  have base : t^k ∣ m := m.pow_rootMultiplicity_dvd a
  have hd : t^(k-1) ∣ derivative m := pow_sub_one_dvd_derivative_of_pow_dvd base
  have hdd : t^(k-2) ∣ derivative (derivative m) := by
    simpa only [Nat.sub_sub] using pow_sub_one_dvd_derivative_of_pow_dvd hd
  have div : t^(2*(k-1)) ∣ (derivative m)^2 - m * derivative (derivative m) := by
    apply dvd_sub
    · rw [mul_comm 2, pow_mul]; exact pow_dvd_pow_of_dvd hd _
    · exact (pow_dvd_pow t (by omega : 2*(k-1) ≤ k+(k-2))).trans
        (by rw [pow_add]; exact mul_dvd_mul base hdd)
  let f (q : AllPaths G s) := pr G (s \ q.2.2.val.val.support.toFinset)
  have eq := congrArg (Polynomial.map (Int.castRingHom ℝ)) (wronskian G s)
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sum,
    ← derivative_map] at eq
  change (derivative m)^2 - m * derivative (derivative m) = ∑ q, f q^2 at eq
  rw [eq] at div
  let q : AllPaths G s :=
    ⟨⟨u, inside u p.val.start_mem_support⟩, ⟨v, inside v p.val.end_mem_support⟩, ⟨p, inside⟩⟩
  have one := square_div a f (k-1) div q
  have mon : (f q).Monic := (matchingPolynomial_monic _).map _
  have lower := (le_rootMultiplicity_iff mon.ne_zero).mpr one
  change k-1 ≤ mult G a (s \ p.val.support.toFinset) at lower; change k ≤ _; omega

omit [DecidableRel G.Adj] in
/-- **Path-cover bound for matching-root multiplicity.**
Suppose a finite simple graph's vertices are partitioned into the supports of $k$ simple paths.
Then every real root of its matching polynomial has multiplicity at most $k$. Single-vertex
paths are allowed and the paths need not be induced. The bound applies to every cover, hence to
a smallest one.

Sources:
- C. D. Godsil, *Real graph polynomials*, §4, as identified in
  [*Algebraic Matching Theory*, p. 4, after Lemma 2.4](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_2/PDF/v2i1r8.pdf#page=4).
- C. Y. Ku and K. B. Wong, [Theorem 1.1, p. 2](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_18/PDF/v18i1p38.pdf#page=2), refer to Godsil’s *Algebraic Combinatorics*, Theorem 4.5, p. 107. -/
public theorem matchingMultiplicity_le_path_cover {I : Type*} [Fintype I] (u v : I → V)
    (paths : ∀ i, G.Path (u i) (v i))
    (disj : Pairwise fun i j =>
      Disjoint (paths i).val.support.toFinset (paths j).val.support.toFinset)
    (cover : ∀ x, ∃ i, x ∈ (paths i).val.support) (a : ℝ) :
    (G.matchingPolynomial.map (Int.castRingHom ℝ)).rootMultiplicity a ≤ Fintype.card I := by
  classical
  let verts (i : I) := (paths i).val.support.toFinset
  have bound (b : Finset I) : mult G a (b.biUnion verts) ≤ b.card := by
    induction b using Finset.induction_on with
    | empty => simp [mult, pr, poly_empty]
    | @insert i b hi ih =>
      let s := (insert i b).biUnion verts
      have hin (x) (hx : x ∈ (paths i).val.support) : x ∈ s :=
        mem_biUnion.mpr ⟨i, mem_insert_self .., List.mem_toFinset.mpr hx⟩
      have path := matchingMultiplicity_delete_path G s (paths i) hin a
      change mult G a s ≤ mult G a (s \ verts i) + 1 at path
      have eq : s \ verts i = b.biUnion verts := by
        have dis : Disjoint (verts i) (b.biUnion verts) := by
          rw [Finset.disjoint_biUnion_right]; intro j hj; exact disj (fun he => hi (he ▸ hj))
        simp [s, biUnion_insert, sdiff_eq_self_of_disjoint dis.symm]
      rw [eq] at path; rw [card_insert_of_notMem hi]; exact path.trans (Nat.add_le_add_right ih _)
  have eq : univ.biUnion verts = univ := by
    ext x; simp only [mem_univ, iff_true, mem_biUnion, true_and]; simpa [verts] using cover x
  have h := bound univ; rw [eq, card_univ] at h; simpa only [mult, pr, pol_univ] using h


omit [Fintype V] [DecidableRel G.Adj] in
open Classical in
/-- **Nonnegative two-vertex deletion difference and its equality case.**
In a finite simple graph induced on $S$, at a real argument $a$ the product of the two
single-deletion values dominates the product of the undeleted and double-deletion values. They
are equal exactly when every simple path between the distinct marked vertices in $S$ has a
path-deleted matching polynomial vanishing at $a$. This also covers disconnected marked
vertices.

Source: Heilmann and Lieb’s identity as stated by Godsil,
[*Algebraic Matching Theory*, Lemma 2.4, p. 4](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_2/PDF/v2i1r8.pdf#page=4).
Both the inequality and its equality criterion follow here by evaluating the sum of real squares. -/
public theorem matchingPolynomial_path_inequality [Finite V] (s : Finset V) {u v : V} (hu : u ∈ s)
    (hv : v ∈ s) (ne : u ≠ v) (a : ℝ) :
    let m (t : Finset V) := ((G.induce (t : Set V)).matchingPolynomial).eval₂ (Int.castRingHom ℝ) a
    let A := m (s.erase u) * m (s.erase v); let B := m s * m ((s.erase u).erase v)
    B ≤ A ∧ (A = B ↔ ∀ p : G.Path u v, (∀ x ∈ p.val.support, x ∈ s) →
      m (s \ p.val.support.toFinset) = 0) := by
  classical
  let _ := Fintype.ofFinite V
  let ev := Polynomial.eval₂RingHom (Int.castRingHom ℝ) a
  have h := congrArg ev (G.matchingPolynomial_path_identity s hu hv ne)
  dsimp only at h; simp only [map_sub, map_mul, map_sum, map_pow] at h
  let f (p : Paths G s u v) := ev (pol G (s \ p.val.val.support.toFinset))
  change _ - _ = ∑ p, f p^2 at h
  refine ⟨sub_nonneg.mp (h ▸ sum_nonneg (fun i _ => sq_nonneg (f i))), ?_⟩
  rw [← sub_eq_zero]
  change ev (pol G (s.erase u)) * ev (pol G (s.erase v)) -
    ev (pol G s) * ev (pol G ((s.erase u).erase v)) = 0 ↔ _
  rw [h, sum_sq_eq_zero_iff]; constructor
  · intro zero p hp; exact zero ⟨p, hp⟩ (mem_univ _)
  · intro zero p _; exact zero p.val p.prop

omit [DecidableRel G.Adj] in
/-- **A Hamiltonian path forces all matching roots to be simple.**
If a finite simple graph has a walk visiting each vertex exactly once, its matching polynomial
has no repeated roots over the complex numbers, even when other edges join nonconsecutive path
vertices.

Source: Ku and Wong, *Maximum Multiplicity of Matching Polynomial Roots and Minimum Path
Cover in General Graphs*, [Theorem 1.2, p. 2](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_18/PDF/v18i1p38.pdf#page=2),
following Godsil's path-cover bound. -/
public theorem matchingPolynomial_nodup_of_hamiltonian {u v : V} {p : G.Walk u v}
    (hp : p.IsHamiltonian) : (G.matchingPolynomial.map (Int.castRingHom ℂ)).roots.Nodup := by
  classical
  let f := G.matchingPolynomial.map (Int.castRingHom ℂ)
  apply Multiset.nodup_iff_count_le_one.mpr; intro z
  by_cases hz : z ∈ f.roots
  · have re : (z.re : ℂ) = z := Complex.ext rfl
      (by simpa using (G.matchingPolynomial_isRealRooted z hz).symm)
    have realBound := matchingMultiplicity_le_path_cover G (I := Unit) (fun _ => u) (fun _ => v)
      (fun _ => ⟨p, hp.isPath⟩) (by rintro ⟨⟩ ⟨⟩ h; exact (h rfl).elim)
      (fun i => ⟨(), hp.mem_support i⟩) z.re
    have map : f = (G.matchingPolynomial.map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
      ext; simp [f]
    change f.roots.count z ≤ 1; rw [count_roots,← re, map]
    change rootMultiplicity (Complex.ofRealHom z.re) _ ≤ _
    rw [← eq_rootMultiplicity_map (f := Complex.ofRealHom) Complex.ofReal_injective]
    simpa using realBound
  · change f.roots.count z ≤ 1; simp [Multiset.count_eq_zero.mpr hz]

end SimpleGraph
