/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ChromaticSymmetric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Stanley's power-sum expansion

Choose a finite labeled palette; do not sort or identify its variables. Each edge subset
contributes one power sum for each of its components, including singleton components.
-/
namespace SimpleGraph.ChromaticPowerSum
open Finset Function MvPolynomial
variable {V I R : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

private abbrev Good (G : SimpleGraph V) (c : V → I) := ∀ x y, G.Adj x y → c x ≠ c y

private abbrev monochrome (c : V → I) (e : Sym2 V) := (e.map c).IsDiag

private abbrev graphOn (A : Finset (Sym2 V)) := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

private instance graphDec (A : Finset (Sym2 V)) : DecidableRel (graphOn A).Adj := fun x y =>
  inferInstanceAs (Decidable (s(x, y) ∈ A ∧ x ≠ y))
omit [DecidableEq V] [DecidableEq I] [Fintype I] in
private lemma good_edges (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) :
    Good G c ↔ ∀ e ∈ G.edgeFinset, ¬monochrome c e := by
  constructor
  · intro h e; induction e using Sym2.ind with
    | _ x y => intro he; exact h x y (by simpa using he)
  · intro h x y he; exact h s(x, y) (by simpa using he)
omit [Fintype I] in
private lemma indicator [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) :
    (if Good G c then (1 : R) else 0) =
      ∑ A ∈ G.edgeFinset.powerset, if ∀ e ∈ A, monochrome c e then (-1 : R) ^ A.card else 0 := by
  classical
  let z (e : Sym2 V) : R := if monochrome c e then -1 else 0
  have prod (A : Finset (Sym2 V)) : ∏ e ∈ A, z e =
      if ∀ e ∈ A, monochrome c e then (-1 : R) ^ A.card else 0 := by
    by_cases all : ∀ e ∈ A, monochrome c e
    · rw [ite_eq_left all, ← prod_const]; exact prod_congr rfl fun e he => ite_eq_left (all e he)
    · rw [ite_eq_right all]; push Not at all; obtain ⟨e, he, no⟩ := all
      exact prod_eq_zero he (ite_eq_right no)
  simp_rw [← prod]; rw [← prod_one_add]; by_cases good : Good G c
  · rw [ite_eq_left good]
    symm; exact prod_eq_one fun e he => by simp [z, (good_edges ..).mp good e he]
  · rw [ite_eq_right good]; symm; rw [good_edges] at good; push Not at good
    obtain ⟨e, he, m⟩ := good
    exact prod_eq_zero he (by simp [z, m])
omit [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I] in
private lemma flat (A : Finset (Sym2 V)) (c : V → I) :
    (∀ e ∈ A, monochrome c e) ↔ ∀ x y, (graphOn A).Adj x y → c x = c y := by
  constructor
  · intro h x y adj; exact h s(x, y) adj.1
  · intro h e; induction e using Sym2.ind with
    | _ x y =>
      intro he; by_cases same : x = y
      · exact congrArg c same
      · exact h _ _ ⟨he, same⟩

private def collapse (A : Finset (Sym2 V)) :
    {c : V → I // ∀ e ∈ A, monochrome c e} ≃ ((graphOn A).ConnectedComponent → I) where
  toFun c := ConnectedComponent.lift c.val fun x y p hp => by
    clear hp
    induction p with
    | nil => rfl
    | cons adj _ ih => exact ((flat A c.val).mp c.prop _ _ adj).trans ih
  invFun f := ⟨f ∘ (graphOn A).connectedComponentMk,
    (flat ..).mpr fun _ _ adj => congrArg f (ConnectedComponent.connectedComponentMk_eq_of_adj adj)⟩
  left_inv _ := rfl
  right_inv f := funext fun C => C.ind fun _ => rfl

/-- **Chromatic color-weight sum.** Sum over all proper vertex colorings from a finite
labeled palette. A vertex $v$ contributes its color weight raised to $d(v)$; taking every
$d(v)=1$ recovers the usual finite-alphabet chromatic symmetric function. Even a vertex
of weight zero still participates in the proper-coloring constraint.

Source: Richard P. Stanley, [*A symmetric function generalization of the chromatic polynomial of a graph*, Definition 2.1, Adv. Math. 111 (1995)](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=2); vertex exponents generalize the usual vertex factors. -/
@[expose] public def colorSum [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℕ) (z : I → R) : R :=
  ∑ c : V → I, if ∀ x y, G.Adj x y → c x ≠ c y then ∏ v, z (c v) ^ d v else 0

/-- **Power-sum term of a spanning edge set.** For each connected component of $(V,A)$
use the power sum of degree equal to its total vertex weight, and multiply these sums.
In the unweighted case the degrees are the sizes of all components, including isolates.

Source: Stanley, [Theorem 2.5, (4), p. 171](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3), defining $p_{\lambda(A)}$ from the component orders. -/
public def term [CommSemiring R] (A : Finset (Sym2 V)) (d : V → ℕ) (z : I → R) : R :=
  ∏ C : (graphOn A).ConnectedComponent, ∑ i, z i ^ (∑ v ∈ C.supp.toFinset, d v)

private lemma factor [CommSemiring R] (A : Finset (Sym2 V)) (d : V → ℕ) (z : I → R) :
    (∑ c : V → I, if ∀ e ∈ A, monochrome c e then ∏ v, z (c v) ^ d v else 0) = term A d z := by
  classical
  let P := univ.filter fun c : V → I => ∀ e ∈ A, monochrome c e
  let f (c : V → I) := ∏ v, z (c v) ^ d v
  let eqv : ↥P ≃ ((graphOn A).ConnectedComponent → I) :=
    (Equiv.subtypeEquivRight (fun c => by simp [P])).trans (collapse (I := I) A)
  rw [← sum_filter]; change (∑ c ∈ P, f c) = _; rw [← sum_coe_sort P f]; unfold term
  rw [Fintype.prod_sum]; apply Fintype.sum_equiv eqv; intro c
  have same (v) : eqv c ((graphOn A).connectedComponentMk v) = c.val v := rfl
  have supp (C : (graphOn A).ConnectedComponent) : C.supp.toFinset =
      univ.filter (fun v => (graphOn A).connectedComponentMk v = C) := by
    ext; simp [ConnectedComponent.mem_supp_iff]
  simp_rw [supp]
  change (∏ v, z (c.val v) ^ d v) =
    ∏ C : (graphOn A).ConnectedComponent, z (eqv c C) ^
      (∑ v ∈ univ.filter (fun v => (graphOn A).connectedComponentMk v = C), d v)
  rw [← prod_fiberwise_of_maps_to (g := (graphOn A).connectedComponentMk) (t := univ)
    (fun _ _ => mem_univ _) (fun v => z (c.val v) ^ d v)]
  apply prod_congr rfl; intro C _; rw [← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl; intro v hv; rw [← same v, (mem_filter.mp hv).2]

/-- **Stanley's signed power-sum expansion.** The sum of proper coloring weights is the
signed sum over all edge subsets of the products of component power sums. This finite-alphabet
identity allows arbitrary vertex exponents and evaluation in any commutative ring. The sign
uses the number of selected edges, not the number of components.

Source: Stanley, [Theorem 2.5, equation (4) and proof, p. 171](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3). The version with
arbitrary vertex exponents and evaluation in any commutative ring is not stated there and is
proved here by the same inclusion–exclusion. -/
public theorem expansion [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℕ) (z : I → R) :
    colorSum G d z = ∑ A ∈ G.edgeFinset.powerset, (-1 : R) ^ A.card * term A d z := by
  classical
  unfold colorSum; let m (c : V → I) := ∏ v, z (c v) ^ d v
  have eq (c : V → I) : (if Good G c then m c else 0) =
      (if Good G c then (1 : R) else 0) * m c := by
    split_ifs <;> simp
  change (∑ c, if Good G c then m c else 0) = _; simp_rw [eq, indicator, sum_mul]
  rw [sum_comm]; apply sum_congr rfl; intro A _
  rw [← factor, mul_sum]; apply sum_congr rfl; intro c _; split_ifs <;> simp [m]

/-- **Component-size partition of a spanning edge subset.** Its parts are precisely the
orders of the connected components, including one for each isolated vertex. They sum to
the order of the ambient graph; no vertices are removed when deleting edges.

Source: Stanley, [Theorem 2.5, p. 171, definition of $\lambda(S)$](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3). -/
public def componentType (A : Finset (Sym2 V)) : (Fintype.card V).Partition where
  parts := univ.val.map fun C : (graphOn A).ConnectedComponent => C.supp.toFinset.card
  parts_pos := by
    intro i hi; obtain ⟨C, _, rfl⟩ := Multiset.mem_map.mp hi
    exact card_pos.mpr (by simpa using C.nonempty_supp)
  parts_sum := by
    change (∑ C : (graphOn A).ConnectedComponent, C.supp.toFinset.card) = _
    simpa only [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] using
      (graphOn A).sum_connectedComponent_ncard_supp

/-- **Chromatic symmetric polynomial on a finite palette.** Set each vertex exponent to
one and give each label its own commuting indeterminate. Coefficients count proper colorings
with prescribed multiplicities; integer coefficients permit the signed expansion.

Source: Stanley, [Definition 2.1, p. 168](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=2), restricted to finitely many variables. -/
public noncomputable def polynomial (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    MvPolynomial (Fin k) ℤ := colorSum G (fun _ => 1) X

/-- **Stanley's power-sum expansion in the polynomial ring.** The chromatic symmetric
polynomial is the alternating sum of Mathlib's power-sum products indexed by the actual
component-size partitions. Both sides use the same finite labeled palette, of any size.

Source: Richard P. Stanley, [*A symmetric function generalization of the chromatic polynomial of a graph*, Theorem 2.5, (4), p. 171](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3). -/
public theorem power_sum (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    polynomial G k =
      ∑ A ∈ G.edgeFinset.powerset, (-1) ^ A.card * psumPart (Fin k) ℤ (componentType A) := by
  rw [polynomial, expansion]; apply sum_congr rfl; intro A _; congr 1
  unfold term psumPart
  simp only [componentType, Multiset.map_map, Finset.sum_const, smul_eq_mul, mul_one]
  rfl

/-- **Symmetry of the finite-alphabet polynomial.** Permuting the variables does not
change the polynomial; this is Mathlib's `MvPolynomial.IsSymmetric` property, not a quotient
that identifies colors that ought to have been counted separately.

Source: Stanley, [Definition 2.1 and discussion, pp. 168–169](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=2). -/
public theorem symmetric (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (polynomial G k).IsSymmetric := by
  rw [power_sum]; intro e; simp only [map_sum, map_mul, map_pow, map_neg, map_one]
  apply sum_congr rfl; intro A _; congr 1
  unfold psumPart; rw [map_multiset_prod, Multiset.map_map]; congr 1
  apply Multiset.map_congr rfl; intro n _; exact rename_psum _ _ _ e

private noncomputable abbrev profile (c : V → I) : I →₀ ℕ := ∑ v : V, Finsupp.single (c v) 1
omit [DecidableEq V] [Fintype I] in
private lemma at_color (c : V → I) (i : I) : profile c i = (univ.filter fun v => c v = i).card := by
  simp only [profile, Finsupp.finsetSum_apply, Finsupp.single_apply, card_filter]
omit [DecidableEq V] [DecidableEq I] [Fintype I] in
private lemma word (c : V → I) : (∏ v : V, (X (c v) : MvPolynomial I ℤ)) =
      monomial (profile c) 1 := by
  rw [MvPolynomial.monomial_sum_one]; rfl

private def coloringEquiv (G : SimpleGraph V) (k : ℕ) :
    {c : V → Fin k // Good G c} ≃ G.Coloring (Fin k) where
  toFun c := Coloring.mk c.val (fun {x y} h => c.prop x y h)
  invFun c := ⟨c, fun _ _ adj => c.valid adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- One proper coloring contributes one monomial; its exponent vector records its fibers.
private lemma coeff_count (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (m : Fin k →₀ ℕ) :
    (polynomial G k).coeff m =
      ((univ.filter fun c : V → Fin k => Good G c ∧ profile c = m).card : ℤ) := by
  classical
  unfold polynomial colorSum; rw [MvPolynomial.coeff_sum]; simp_rw [pow_one, word]
  simp only [card_filter, Nat.cast_sum]; apply sum_congr rfl; intro c _
  change (if Good G c then monomial (profile c) (1 : ℤ) else 0).coeff m =
    ((if Good G c ∧ profile c = m then 1 else 0 : ℕ) : ℤ)
  by_cases good : Good G c
  · rw [ite_eq_left good]; simp only [MvPolynomial.coeff_monomial, and_iff_right good]
    split_ifs <;> rfl
  · rw [ite_eq_right good, ite_eq_right (fun h => good h.1)]; simp

/-- **Coefficient equals the existing chromatic profile count.** The coefficient of the
monomial with exponent vector $m$ is the number of proper colorings using label $i$ exactly
$m_i$ times, with no division by permutations of color labels or by graph automorphisms.

Source: Stanley, [Definition 2.1 and Proposition 2.4, pp. 168–170](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3), for the coloring interpretation of the coefficients. -/
public theorem coefficient (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (m : Fin k →₀ ℕ) :
    (polynomial G k).coeff m = (G.chromaticProfileCount k m : ℤ) := by
  classical
  let P := univ.filter fun c : V → Fin k => Good G c ∧ profile c = m
  rw [coeff_count]; congr 1; unfold chromaticProfileCount
  let f := coloringEquiv G k
  have h (c : ↥P) : Good G c.val := (mem_filter.mp c.prop).2.1
  let g (c : ↥P) := f ⟨c.val, h c⟩
  have ok (c : ↥P) (i : Fin k) : Nat.card {v // g c v = i} = m i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change (univ.filter fun v => c.val v = i).card = _
    rw [← at_color, (mem_filter.mp c.prop).2.2]
  let e : ↥P ≃ {c : G.Coloring (Fin k) // ∀ i, Nat.card {v : V // c v = i} = m i} :=
    { toFun := fun c => ⟨g c, ok c⟩
      invFun := fun c => ⟨c.val, mem_filter.mpr ⟨mem_univ _, fun _ _ a => c.val.valid a, by
        ext i; rw [at_color, ← c.prop i, Nat.card_eq_fintype_card, Fintype.card_subtype]⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change P.card = _; rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **The polynomial family is the chromatic symmetric function in profile notation.**
Equality at every finite palette size is equivalent to the library's existing relation
of having the same chromatic symmetric function, with no hypothesis on the vertex labels.

Source: Stanley, [Definition 2.1, pp. 168–169](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=2), for the finite-color specializations. -/
public theorem profile_iff {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] :
    G.SameChromaticSymmetricFunction H ↔ ∀ k, polynomial G k = polynomial H k := by
  constructor
  · intro same k; ext m; rw [coefficient, coefficient, same k m]
  · intro same k m; let d := Finsupp.equivFunOnFinite.symm m
    have eq := congrArg (fun p : MvPolynomial (Fin k) ℤ => p.coeff d) (same k)
    rw [coefficient, coefficient] at eq; exact_mod_cast eq

/-- **Signed component-type count.** For a given multiset of positive integers, subtract
the number of odd-sized edge subsets of that component type from the number of even-sized
ones. This is the power-sum coefficient before evaluation at a finite palette.

Source: Stanley, [Theorem 2.5, (4), p. 171](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3), grouping equal $\lambda(S)$. -/
public def signedCount (G : SimpleGraph V) [DecidableRel G.Adj] (t : Multiset ℕ) : ℤ :=
  ∑ A ∈ G.edgeFinset.powerset.filter (fun A => (componentType A).parts = t), (-1 : ℤ) ^ A.card

private def supportTypes (G : SimpleGraph V) [DecidableRel G.Adj] :=
  G.edgeFinset.powerset.image fun A => (componentType A).parts

private noncomputable def basis (k : ℕ) (t : Multiset ℕ) := (t.map (psum (Fin k) ℤ)).prod

private lemma grouped (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {S : Finset (Multiset ℕ)}
    (sub : supportTypes G ⊆ S) :
    polynomial G k = ∑ t ∈ S, C (signedCount G t) * basis k t := by
  rw [power_sum, ← sum_fiberwise_of_maps_to (g := fun A => (componentType A).parts) (t := S)
    (fun A h => sub (mem_image_of_mem _ h))]
  apply sum_congr rfl; intro t _
  rw [signedCount, map_sum, sum_mul]; apply sum_congr rfl; intro A h
  rw [map_pow, map_neg, map_one]; congr 1; exact congrArg (basis k) (mem_filter.mp h).2

private lemma zero_off (G : SimpleGraph V) [DecidableRel G.Adj] {t} (no : t ∉ supportTypes G) :
    signedCount G t = 0 := by
  unfold signedCount; apply sum_eq_zero; intro A h; obtain ⟨a, eq⟩ := mem_filter.mp h
  exact (no (mem_image.mpr ⟨A, a, eq⟩)).elim

private lemma parts_pos (G : SimpleGraph V) [DecidableRel G.Adj] {t} (h : t ∈ supportTypes G) :
    ∀ i ∈ t, 0 < i := by
  obtain ⟨A, _, rfl⟩ := mem_image.mp h; exact fun _ m => (componentType A).parts_pos m

private noncomputable abbrev slots (t : Multiset ℕ) := t.toList.length

private noncomputable abbrev part (t : Multiset ℕ) := t.toList.get

private noncomputable def weightVec {k : ℕ} (t : Multiset ℕ) (f : Fin (slots t) → Fin k) :
    Fin k →₀ ℕ := ∑ j, Finsupp.single (f j) (part t j)

private lemma slot_parts (t : Multiset ℕ) : univ.val.map (part t) = t := by
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

private lemma basis_coeff (k : ℕ) (t : Multiset ℕ) (m : Fin k →₀ ℕ) :
    (basis k t).coeff m =
      ((univ.filter fun f : Fin (slots t) → Fin k => weightVec t f = m).card : ℤ) := by
  classical
  have expand : basis k t = ∏ j : Fin (slots t), psum (Fin k) ℤ (part t j) := by
    unfold basis; conv_lhs => rw [← slot_parts t, Multiset.map_map]
    rfl
  rw [expand]
  simp only [psum, Fintype.prod_sum, X_pow_eq_monomial, ← monomial_sum_one,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [card_filter, Nat.cast_sum]; apply sum_congr rfl; intro f _
  change (if weightVec t f = m then (1 : ℤ) else 0) = _; split_ifs <;> rfl

private noncomputable abbrev witness (t : Multiset ℕ) := weightVec t id

private lemma witness_apply (t : Multiset ℕ) (i) : witness t i = part t i := by
  simp [witness, weightVec, Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma diagonal_coeff (t : Multiset ℕ) : 0 < (basis (slots t) t).coeff (witness t) := by
  rw [basis_coeff, Int.natCast_pos]; exact card_pos.mpr ⟨id, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

-- To hit a positive power in every target variable, an assignment must be surjective.
-- At equal length it is bijective, and its exponent vector then determines the parts.
private lemma triangle {s t : Multiset ℕ} (pos : ∀ i ∈ t, 0 < i) (le : slots s ≤ slots t)
    (ne : s ≠ t) :
    (basis (slots t) s).coeff (witness t) = 0 := by
  rw [basis_coeff]
  suffices z : (univ.filter (fun f : Fin (slots s) → Fin (slots t) =>
      weightVec s f = witness t)).card = 0 by rw [z]; rfl
  rw [card_eq_zero, filter_eq_empty_iff]; intro f _ eq
  have atI (i : Fin (slots t)) := congrArg (fun d : Fin (slots t) →₀ ℕ => d i) eq
  simp only [weightVec, Finsupp.finsetSum_apply, Finsupp.single_apply] at atI
  have sur : Surjective f := by
    intro i; by_contra! none; have h := atI i; simp [none] at h
    exact (Nat.ne_of_gt (pos _ (by apply Multiset.mem_toList.mp; exact List.get_mem ..))) h.symm
  have eqn : Fintype.card (Fin (slots s)) = Fintype.card (Fin (slots t)) :=
    le_antisymm (by simpa using le) (Fintype.card_le_of_surjective f sur)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur, eqn⟩)
  have sizes (i : Fin (slots s)) : part s i = part t (e i) := by
    have h := atI (e i)
    simpa [e.injective.eq_iff, show (f : Fin (slots s) → Fin (slots t)) = e from rfl] using h
  have vals : (univ : Finset (Fin (slots s))).val.map (part s) = univ.val.map (part t) := by
    have all : (univ : Finset (Fin (slots t))) = univ.map e.toEmbedding := by ext; simp
    rw [all]; change _ = (univ.val.map e).map (part t); rw [Multiset.map_map]
    exact Multiset.map_congr rfl (fun i _ => sizes i)
  exact ne ((slot_parts s).symm.trans (vals.trans (slot_parts t)))

private lemma separate {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (same : ∀ t ∈ supportTypes G ∪ supportTypes H,
      polynomial G (slots t) = polynomial H (slots t)) :
    ∀ t, signedCount G t = signedCount H t := by
  classical
  let S := supportTypes G ∪ supportTypes H
  have gh : supportTypes G ⊆ S := subset_union_left
  have hh : supportTypes H ⊆ S := subset_union_right
  intro t; by_contra bad
  let D := S.filter fun s => signedCount G s ≠ signedCount H s
  have inS : t ∈ S := by
    by_contra h
    exact bad ((zero_off G (fun a => h (gh a))).trans (zero_off H (fun a => h (hh a))).symm)
  obtain ⟨a, ha, maxi⟩ := D.exists_max_image slots ⟨t, mem_filter.mpr ⟨inS, bad⟩⟩
  have pos : ∀ i ∈ a, 0 < i := (mem_union.mp (mem_filter.mp ha).1).elim (parts_pos G) (parts_pos H)
  let k := slots a; let m := witness a
  have h := congrArg (fun p : MvPolynomial (Fin k) ℤ => p.coeff m) (same a (mem_filter.mp ha).1)
  rw [grouped G k gh, grouped H k hh, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at h
  simp only [coeff_C_mul] at h
  have tail : ∀ x ∈ S, x ≠ a → signedCount G x * (basis k x).coeff m =
      signedCount H x * (basis k x).coeff m := by
    intro x hx ne; by_cases diff : signedCount G x = signedCount H x
    · rw [diff]
    · rw [triangle pos (maxi x (mem_filter.mpr ⟨hx, diff⟩)) ne, mul_zero, mul_zero]
  have ax := (mem_filter.mp ha).1
  rw [← add_sum_erase _ _ ax,
    ← add_sum_erase _ (fun x => signedCount H x * (basis k x).coeff m) ax] at h
  have rem := sum_congr (s₁ := S.erase a) rfl
    (fun x hx => tail x (mem_erase.mp hx).2 (mem_erase.mp hx).1)
  rw [rem] at h
  exact (mem_filter.mp ha).2 (mul_right_cancel₀ (ne_of_gt (diagonal_coeff a)) (add_right_cancel h))

/-- **The signed power-sum counts are a complete invariant for profile equality.** Two
graphs have the same chromatic symmetric function in the library's profile sense exactly
when their signed counts agree for every component-size multiset. To separate two different
count tables, use one distinct variable for each part of a differing type of maximal length.
A shorter type cannot use that many variables, and equal length forces a bijection of parts.

Source: Stanley, [discussion of symmetric-function bases, pp. 169–170, and Theorem 2.5, p. 171](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3); the finite-palette separating argument is given here. -/
public theorem signed_iff {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] :
    G.SameChromaticSymmetricFunction H ↔ ∀ t, signedCount G t = signedCount H t := by
  classical
  let S := supportTypes G ∪ supportTypes H
  have gh : supportTypes G ⊆ S := subset_union_left
  have hh : supportTypes H ⊆ S := subset_union_right
  rw [profile_iff]; constructor
  · intro same; exact separate G H (fun t _ => same (slots t))
  · intro same k; rw [grouped G k gh, grouped H k hh]; simp_rw [same]

/-- **Finite comparison of chromatic symmetric functions.** Compare the signed counts on
the union of the two finite supports. Types outside this union contribute zero to both
functions. The test uses spanning edge subsets rather than an infinite search over palettes.

Source: Stanley, [Theorem 2.5, p. 171](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3), grouped by component type. -/
public def compareTypes {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] : Bool :=
  decide (∀ t ∈ supportTypes G ∪ supportTypes H, signedCount G t = signedCount H t)

/-- **Correctness of the finite comparison.** A successful comparison certifies agreement
of every labeled multiplicity profile at every palette size, not just equality of the total
numbers of proper colorings.

Source: Stanley, [Theorem 2.5, p. 171](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3). The correctness of this finite comparison is not stated there and is proved here from the
separation of the power-sum count tables. -/
public theorem compareTypes_spec {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] :
    compareTypes G H = true ↔ G.SameChromaticSymmetricFunction H := by
  rw [signed_iff, compareTypes, decide_eq_true_eq]; constructor
  · intro h t; by_cases m : t ∈ supportTypes G ∪ supportTypes H
    · exact h t m
    · rw [zero_off G (fun a => m (mem_union_left _ a)),
        zero_off H (fun a => m (mem_union_right _ a))]
  · exact fun h t _ => h t

/-- **Evaluation at general color weights.** A ring evaluation substitutes the given color
weights in the finite polynomial. Unit weights give the number of proper colorings
via the integer cast into the chosen ring.

Source: Stanley, [Definition 2.1 and Proposition 2.2, pp. 168–169](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=2). -/
public theorem evaluate [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (z : Fin k → R) :
    eval₂Hom (Int.castRingHom R) z (polynomial G k) = colorSum G (fun _ => 1) z := by
  unfold polynomial colorSum; rw [map_sum]; apply sum_congr rfl; intro c _; split_ifs <;> simp

/-- **Principal specialization loses the component sizes.** Setting every variable to one
gives the ordinary proper-coloring count: each edge subset $A$ contributes $(-1)^{|A|}$
times the palette size raised to its number of components. Before specialization the
partition records all their individual sizes.

Source: Stanley, [Proposition 2.2, p. 169 and Theorem 2.5, p. 171](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3). -/
public theorem all_ones (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (Nat.card (G.Coloring (Fin k)) : ℤ) =
      ∑ A ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ A.card * (k : ℤ) ^ (componentType A).parts.card := by
  classical
  have lhs : colorSum G (fun _ => 1) (fun _ : Fin k => (1 : ℤ)) =
      (Nat.card (G.Coloring (Fin k)) : ℤ) := by
    unfold colorSum; simp only [one_pow, prod_const_one]
    rw [← Nat.card_congr (coloringEquiv G k), Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Nat.cast_sum]
    apply sum_congr rfl; intro c _; change (if Good G c then (1 : ℤ) else 0) = _; split_ifs <;> rfl
  rw [← lhs, expansion]; apply sum_congr rfl; intro A _; congr 1; simp [term, componentType]

private def identify {a b : V} (ne : a ≠ b) (v : V) : {x : V // x ≠ b} :=
  if h : v = b then ⟨a, ne⟩ else ⟨v, h⟩
omit [Fintype V] in
private lemma id_old {a b : V} (ne : a ≠ b) (v : {x : V // x ≠ b}) : identify ne v.val = v := by
  simp [identify, v.prop]
omit [Fintype V] in
private lemma id_pair {a b : V} (ne : a ≠ b) : identify ne a = identify ne b := by
  simp [identify, ne]

private def paired {a b : V} (ne : a ≠ b) : {c : V → I // c a = c b} ≃ ({x : V // x ≠ b} → I) where
  toFun c v := c.val v.val
  invFun d := ⟨d ∘ identify ne, congrArg d (id_pair ne)⟩
  left_inv c := by apply Subtype.ext; funext v; by_cases h : v = b <;> simp [identify, h, c.prop]
  right_inv d := by funext v; exact congrArg d (id_old ne v)
omit [Fintype V] in
private lemma admissible {a b : V} {G : SimpleGraph V} (ne : a ≠ b) (gap : ¬G.Adj a b)
    {x y} (adj : G.Adj x y) : identify ne x ≠ identify ne y := by
  have rev := fun (h : G.Adj b a) => gap h.symm; have xy := adj.ne
  by_cases xb : x = b <;> by_cases yb : y = b <;> simp [identify, xb, yb, Subtype.ext_iff] <;> grind
omit [Fintype V] [Fintype I] [DecidableEq I] in
private lemma quotient_good {a b : V} {G : SimpleGraph V} (ne : a ≠ b) (gap : ¬G.Adj a b)
    (c : {x : V // x ≠ b} → I) :
    Good (G.map (identify ne)) c ↔ Good G (c ∘ identify ne) := by
  constructor
  · intro good x y h; exact good _ _ (map_adj_apply' h (admissible ne gap h))
  · rintro good _ _ ⟨_, x, y, h, rfl, rfl⟩; exact good x y h
omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
private lemma new_good {a b : V} (ne : a ≠ b) (G : SimpleGraph V) (c : V → I) :
    Good (G ⊔ edge a b) c ↔ Good G c ∧ c a ≠ c b := by
  constructor
  · intro h; exact ⟨fun x y he => h _ _ (Or.inl he), h _ _ (Or.inr (by simp [edge_adj, ne]))⟩
  · rintro ⟨ok, diff⟩ x y (h | h)
    · exact ok _ _ h
    · rw [edge_adj] at h; rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact diff
      · exact diff.symm

open Classical in
/-- **Vertex-weighted deletion and contraction.** Start with the deletion graph $G$, in
which $a$ and $b$ are distinct nonadjacent vertices. Its coloring sum splits into the sum for
$G+ab$ and that for the quotient identifying $b$ with $a$. In the quotient, add the vertex
exponents in each fiber; an ordinary unweighted contraction would lose a variable factor.

Source: Stanley, [discussion of deletion–contraction on p. 168 and Definition 2.1](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=2), for the ordinary polynomial and the coloring definition; the vertex-weighted identity is derived here by separating equal from different endpoint colors. -/
public theorem contraction [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (ne : a ≠ b) (gap : ¬G.Adj a b) (d : V → ℕ) (z : I → R) :
    let f : V → {v : V // v ≠ b} := fun v => if h : v = b then ⟨a, ne⟩ else ⟨v, h⟩
    colorSum G d z = colorSum (G ⊔ edge a b) d z +
      colorSum (G.map f) (fun v => ∑ x ∈ univ.filter (fun x => f x = v), d x) z := by
  classical
  dsimp only; let f := identify ne; let P := univ.filter (fun c : V → I => c a = c b)
  let m (c : V → I) := ∏ v, z (c v) ^ d v
  have decomp (c : V → I) : (if Good G c then m c else 0) =
      (if Good (G ⊔ edge a b) c then m c else 0) +
      if c a = c b then (if Good G c then m c else 0) else 0 := by
    simp only [new_good ne]; by_cases eq : c a = c b <;> by_cases g : Good G c <;> simp [eq, g]
  unfold colorSum; change (∑ c, if Good G c then m c else 0) = _
  rw [sum_congr rfl (fun c _ => decomp c), sum_add_distrib]; congr 1
  rw [← sum_filter]; change (∑ c ∈ P, if Good G c then m c else 0) = _; rw [← sum_coe_sort]
  let eqv : ↥P ≃ ({v : V // v ≠ b} → I) :=
    (Equiv.subtypeEquivRight (fun c => by simp [P])).trans (paired ne)
  apply Fintype.sum_equiv eqv; intro c
  have k : (eqv c) ∘ f = c.val :=
    (paired (I := I) ne).left_inv ⟨c.val, (mem_filter.mp c.prop).2⟩ |> congrArg Subtype.val
  have good : Good (G.map f) (eqv c) ↔ Good G c.val := (quotient_good ne gap _).trans (by rw [k])
  change (if Good G c.val then m c.val else 0) = if Good (G.map f) (eqv c) then _ else _
  by_cases g : Good G c.val
  · rw [ite_eq_left g, ite_eq_left (good.mpr g)]; unfold m
    rw [← prod_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => mem_univ _)
      (fun v => z (c.val v) ^ d v)]
    apply prod_congr rfl; intro i _; rw [← prod_pow_eq_pow_sum]
    apply prod_congr rfl; intro v hv; have eq := congrFun k v; change eqv c (f v) = _ at eq
    rw [← eq, (mem_filter.mp hv).2]
  · rw [ite_eq_right g, ite_eq_right (good.not.mpr g)]

/-- **Stability under dropping the last color.** Setting the last variable to zero changes
the polynomial on $k+1$ colors into the one on $k$ colors. This also holds at $k=0$,
including for the empty graph. It makes the finite-palette family compatible across sizes.

Source: Stanley, [Definition 2.1 and the finite specialization, pp. 168–169](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=2). -/
public theorem drop_last (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    eval₂Hom (C : ℤ →+* MvPolynomial (Fin k) ℤ) (Fin.lastCases 0 (fun i => X i))
      (polynomial G (k + 1)) = polynomial G k := by
  let f := eval₂Hom (C : ℤ →+* MvPolynomial (Fin k) ℤ) (Fin.lastCases 0 (fun i => X i))
  have power (d : ℕ) (pos : 0 < d) : f (psum (Fin (k + 1)) ℤ d) = psum (Fin k) ℤ d := by
    rw [psum, map_sum, Fin.sum_univ_castSucc]; simp [f, psum, pos.ne']
  rw [power_sum, power_sum]; change f _ = _; rw [map_sum]; apply sum_congr rfl; intro A _
  rw [map_mul, map_pow, map_neg, map_one]; congr 1
  unfold psumPart; rw [map_multiset_prod, Multiset.map_map]; congr 1
  apply Multiset.map_congr rfl; intro d hd; exact power d ((componentType A).parts_pos hd)

private lemma smaller_equal {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {k N : ℕ} (le : k ≤ N) :
    polynomial G N = polynomial H N → polynomial G k = polynomial H k := by
  induction N, le using Nat.le_induction with
  | base => exact id
  | succ n _ ih => intro same; apply ih; rw [← drop_last G n, same, drop_last H n]

private lemma slot_bound (G : SimpleGraph V) [DecidableRel G.Adj] {t} (h : t ∈ supportTypes G) :
    slots t ≤ Fintype.card V := by
  obtain ⟨A, _, rfl⟩ := mem_image.mp h
  simp only [slots, Multiset.length_toList, componentType, Multiset.card_map, Finset.card_val,
    card_univ]
  exact Fintype.card_le_of_surjective (graphOn A).connectedComponentMk Quot.mk_surjective

/-- **One large enough palette detects every coefficient.** For two finite graphs one
needs only the polynomial on as many labeled colors as the larger vertex count. In particular,
equality at that palette is equivalent to equality at *all* finite palettes. The bound is
sufficient and is not asserted to be optimal for a particular graph pair.

Source: Stanley, [pp. 169–171, homogeneous symmetric functions and Theorem 2.5](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3). The palette bound is not stated there and is proved here from the separation, using at most
one color per component. -/
public theorem sufficient_palette {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    {N : ℕ} (g : Fintype.card V ≤ N) (h : Fintype.card W ≤ N) :
    G.SameChromaticSymmetricFunction H ↔ polynomial G N = polynomial H N := by
  refine ⟨fun eq => (profile_iff ..).mp eq N, fun eq => (signed_iff ..).mpr ?_⟩
  apply separate; intro t m; apply smaller_equal _ eq
  exact (mem_union.mp m).elim (fun p => (slot_bound G p).trans g)
    (fun p => (slot_bound H p).trans h)

/-- **Executable multiplicity count.** The existing profile count can equivalently be computed
by filtering the finite set of all palette assignments for the adjacency constraint and the
requested color-class sizes. This avoids making an arbitrary choice of a `Fintype` of colorings.

Source: Stanley, [Definition 2.1 and Proposition 2.4, pp. 168–170](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3). -/
public theorem count_filter (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (m : Fin k → ℕ) :
    G.chromaticProfileCount k m =
      (univ.filter fun c : V → Fin k => (∀ x y, G.Adj x y → c x ≠ c y) ∧
        ∀ i, (univ.filter fun v => c v = i).card = m i).card := by
  classical
  let d := Finsupp.equivFunOnFinite.symm m
  have h := (coefficient G k d).symm.trans (coeff_count G k d)
  have eq : G.chromaticProfileCount k m =
      (univ.filter fun c : V → Fin k => Good G c ∧ profile c = d).card := by exact_mod_cast h
  rw [eq]; apply congrArg Finset.card; apply filter_congr; intro c _; apply and_congr_right; intro _
  exact ⟨fun e i => by rw [← at_color, e]; rfl,
    fun p => Finsupp.ext fun i => (at_color c i).trans (p i)⟩

/-- **Principal specialization grouped by component type.** An ordinary coloring count sees
the signed component-type counts only through the *number* of parts. Distinct types of equal
length therefore carry the same power of the palette size.

Source: Stanley, [Proposition 2.2 and Theorem 2.5, pp. 169, 171](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=3). -/
public theorem principal_grouped (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S : Finset (Multiset ℕ))
    (cover : ∀ A ∈ G.edgeFinset.powerset, (componentType A).parts ∈ S) :
    (Nat.card (G.Coloring (Fin k)) : ℤ) = ∑ t ∈ S, signedCount G t * (k : ℤ) ^ t.card := by
  rw [all_ones, ← sum_fiberwise_of_maps_to cover
    (fun A => (-1 : ℤ) ^ A.card * (k : ℤ) ^ (componentType A).parts.card)]
  apply sum_congr rfl; intro t _; rw [signedCount, sum_mul]
  apply sum_congr rfl; intro A h; rw [(mem_filter.mp h).2]

end SimpleGraph.ChromaticPowerSum
