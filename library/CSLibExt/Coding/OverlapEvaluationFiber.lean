/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Exact identification from overlapping sets of polynomial evaluations

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409. The book states efficient completeness through
t−k erasures for two size-t sets. The unequal-set decoder, rank and nullity, exact fiber counts
and converse are established here. The model has erasures, not corruptions, and no runtime or
security claim is made.
-/

namespace Cslib.CodingTheory.OverlapEvaluation

open Polynomial Lagrange Finset Module

variable {F : Type*} [Field F] [DecidableEq F] {k : ℕ}

/-- **Partial evaluation table.** For a polynomial $f$ over a field and a finite set $S$,
store $f(a)$ at each $a∈S$; at other inputs the entry is absent. Equal values at distinct
nodes are still different evaluation pairs.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409. The book states $(t-k)$-completeness with
efficient implementation for size-$t$ sets; here the partial lookup allows any finite $S$. -/
@[expose] public noncomputable def table (S : Finset F) (f : F[X]) (a : F) : Option F :=
  if a ∈ S then some (f.eval a) else none

/-- **Interpolate the visible query entries.** For a query set $J$, degree cutoff $k$ and
partial table $v$, discard absent entries, interpolate on all remaining nodes and return the
polynomial only if there are at least $k$ nodes and its degree is below $k$. Thus inconsistent
extra observations are not silently ignored.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409. The book states $(t-k)$-completeness and
efficient implementation for equal-size sets; here Lagrange interpolation gives an algebraic
decoder with no runtime estimate. -/
@[expose] public noncomputable def decode (J : Finset F) (k : ℕ) (v : F → Option F) : Option F[X] :=
  let T := J.filter fun a ↦ (v a).isSome
  let p := interpolate T id fun a ↦ (v a).getD 0
  if k ≤ T.card ∧ p.degree < k then some p else none

omit [DecidableEq F] in
private lemma agree_eq {T : Finset F} {f g : F[X]} (hf : f.degree < T.card) (hg : g.degree < T.card)
    (he : ∀ a ∈ T, f.eval a = g.eval a) : f = g := by
  classical
  rw [eq_interpolate (v := id) Function.injective_id.injOn hf,
    eq_interpolate (v := id) Function.injective_id.injOn hg]
  simp only [interpolate_apply, id_eq]
  exact sum_congr rfl fun a ha ↦ by rw [he a ha]

/-- **Decoder specification for arbitrary erasure data.** Let $T$ consist of the query nodes
where a partial field-valued table is present. A polynomial $f$ is returned precisely when
$|T|≥k$, its degree is below $k$, and its evaluations match every entry on $T$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409, give $(t-k)$-completeness and efficient
implementation for two size-$t$ sets; this equivalence also tests consistency. -/
public theorem decode_spec (J : Finset F) (v : F → Option F) (f : F[X]) :
    let T := J.filter fun a ↦ (v a).isSome
    decode J k v = some f ↔ k ≤ T.card ∧ f.degree < k ∧ ∀ a ∈ T, v a = some (f.eval a) := by
  intro T
  let p := interpolate T id fun a ↦ (v a).getD 0
  have hp (a) (ha : a ∈ T) : p.eval a = (v a).getD 0 :=
    eval_interpolate_at_node (v := id) _ Function.injective_id.injOn ha
  have hv (a) (ha : a ∈ T) : v a = some (p.eval a) := by
    rw [hp a ha]
    have h := (mem_filter.mp ha).2
    cases he : v a <;> simp_all
  change (if k ≤ T.card ∧ p.degree < k then some p else none) = some f ↔ _
  constructor
  · split <;> rename_i h
    · intro he; rw [← Option.some.inj he]; exact ⟨h.1, h.2, hv⟩
    · simp
  · rintro ⟨hT, hf, he⟩
    have hpf : p = f := agree_eq (degree_interpolate_lt _ Function.injective_id.injOn)
      (hf.trans_le (by exact_mod_cast hT))
      (fun a ha ↦ Option.some.inj ((hv a ha).symm.trans (he a ha)))
    simp only [hpf, hT, hf, and_self, ite_true]

private lemma common (S J : Finset F) (f : F[X]) :
    (J.filter fun a ↦ (table S f a).isSome) = S ∩ J := by ext; simp [table, and_comm]

/-- **Recovery at the overlap threshold.** For finite sets $S,J$ over a field and a polynomial
of degree below $k$, the erasure decoder returns that polynomial exactly when $|S∩J|≥k$, and
returns none below that threshold. For $|S|=|J|=t$ and $k≤t$ this is equivalent to at most
$t-k$ missing points of $S$; this subtraction is nonnegative.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Lemma 21.2.1 and Algorithm 21.2.1, p. 409. The lemma states $(t-k)$-completeness and
polynomial-time implementability; here arbitrary set sizes are allowed and the returned option is
specified exactly, without a cost claim. -/
public theorem recovery (S J : Finset F) (f : F[X]) (hf : f.degree < k) :
    decode J k (table S f) = (if k ≤ (S ∩ J).card then some f else none) ∧
      ∀ t, S.card = t → J.card = t → k ≤ t → ((S \ J).card ≤ t - k ↔ k ≤ (S ∩ J).card) := by
  constructor
  · split <;> rename_i h
    · apply (decode_spec ..).mpr
      rw [common]; exact ⟨h, hf, fun a ha ↦ by simp [table, (mem_inter.mp ha).1]⟩
    · simp [decode, common, h]
  · intro t hS _ hk
    have := card_sdiff_add_card_inter S J; omega

/-- **Observation map on the message space.** Over a field, restrict evaluation of each
polynomial of degree below $k$ to the set $S∩J$. This is a linear map; a coordinate is a
field value at a common node, not a guessed value for an erasure.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409. The book states efficient $(t-k)$-complete
recovery for two size-$t$ sets; the linear observation map here permits unequal sizes. -/
public noncomputable def observe (S J : Finset F) (k : ℕ) :
    degreeLT F k →ₗ[F] ((S ∩ J : Finset F) → F) :=
  LinearMap.pi fun a ↦ (leval a.val).comp (degreeLT F k).subtype

private lemma inj_of_enough (S J : Finset F) (h : k ≤ (S ∩ J).card) :
    Function.Injective (observe S J k) := by
  intro f g he
  apply Subtype.ext
  apply agree_eq (T := S ∩ J) ((mem_degreeLT.mp f.property).trans_le (by exact_mod_cast h))
    ((mem_degreeLT.mp g.property).trans_le (by exact_mod_cast h))
  exact fun a ha ↦ congrFun he ⟨a, ha⟩

/-- **Rank and nullity of common evaluations.** For arbitrary finite node sets $S,J$ in a
field, let $u=|S∩J|$. The observation of degree-below-$k$ messages has rank $\min(k,u)$
and kernel dimension $\max(0,k-u)$. Below the threshold, interpolation at the common nodes
makes every assignment attainable; above it, restriction is injective.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Lemma 21.2.1, p. 409, gives $(t-k)$-completeness and efficient implementation for
equal-size sets; here the ranks on both sides are proved. -/
public theorem ranks (S J : Finset F) (k : ℕ) :
    let M := observe S J k
    finrank F M.range = min k (S ∩ J).card ∧ finrank F M.ker = k - (S ∩ J).card := by
  intro M
  have hd : finrank F (degreeLT F k) = k := (degreeLTEquiv F k).finrank_eq.trans (finrank_fin_fun F)
  have hr : finrank F M.range = min k (S ∩ J).card := by
    by_cases h : k ≤ (S ∩ J).card
    · rw [min_eq_left h]; exact (LinearMap.finrank_range_of_inj (inj_of_enough S J h)).trans hd
    · rw [min_eq_right (by omega), show M.range = ⊤ from LinearMap.range_eq_top.mpr ?_]
      · simp [finrank_fintype_fun_eq_card]
      · intro y
        let p := interpolate univ (fun a : (S ∩ J : Finset F) ↦ a.val) y
        have hp : p.degree < k := (degree_interpolate_lt y Subtype.val_injective.injOn).trans_le (by
          simp only [card_univ, Fintype.card_coe]; exact_mod_cast le_of_not_ge h)
        exact ⟨⟨p, mem_degreeLT.mpr hp⟩, funext fun a ↦
          eval_interpolate_at_node y Subtype.val_injective.injOn (mem_univ a)⟩
  have := M.finrank_range_add_finrank_ker; omega

/-- **Finite set of compatible messages.** Given a finite field, query set $J$, degree cutoff
$k$ and any partial table $v$, enumerate coefficient vectors of length $k$ and retain precisely
the resulting polynomials matching all present entries on $J$. The table is not read outside
$J$, and absent entries impose no constraint.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Lemma 21.2.1 and Algorithm 21.2.1, p. 409. The book states efficient $(t-k)$-complete
recovery for equal-size sets; this finite enumeration also represents ambiguity and is not the
efficient algorithm of the book. -/
public noncomputable def candidates [Fintype F] (J : Finset F) (k : ℕ) (v : F → Option F) :
    Finset F[X] := by
  classical
  exact (univ.image fun u ↦ ((degreeLTEquiv F k).symm u).val).filter (fun g ↦
    ∀ a ∈ J.filter (fun x ↦ (v x).isSome), v a = some (g.eval a))

private lemma mem_cand [Fintype F] (J : Finset F) (v : F → Option F) (g : F[X]) :
    g ∈ candidates J k v ↔ g.degree < k ∧
      ∀ a ∈ J.filter (fun x ↦ (v x).isSome), v a = some (g.eval a) := by
  classical
  rw [candidates, mem_filter]; apply and_congr_left; intro _
  constructor
  · intro h
    obtain ⟨u, _, rfl⟩ := mem_image.mp h
    exact mem_degreeLT.mp ((degreeLTEquiv F k).symm u).property
  · intro h
    let p : degreeLT F k := ⟨g, mem_degreeLT.mpr h⟩
    exact mem_image.mpr ⟨degreeLTEquiv F k p, mem_univ _, by simp [p]⟩

private lemma mem_true [Fintype F] (S J : Finset F) (f g : F[X]) :
    g ∈ candidates J k (table S f) ↔ g.degree < k ∧ ∀ a ∈ S ∩ J, g.eval a = f.eval a := by
  rw [mem_cand, common]; apply and_congr_right; intro _
  apply forall_congr'; intro a; apply forall_congr'; intro ha
  simp only [table, ite_eq_left (mem_inter.mp ha).1, Option.some.injEq, eq_comm]

/-- **Exact fiber size for an attained observation.** Over a finite field of size $q$, store
a degree-below-$k$ polynomial $f$ on $S$ and query $J$. Exactly $q^{\max(0,k-|S∩J|)}$
polynomials of degree below $k$ are compatible with the returned entries. This equals one
above or at the threshold, and covers empty overlap as well as $k=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Lemma 21.2.1, p. 409, states $(t-k)$-completeness and efficient implementation for
equal-size sets. The exact finite fiber count is derived here. -/
public theorem fiber_card [Fintype F] (S J : Finset F) (f : F[X]) (hf : f.degree < k) :
    (candidates J k (table S f)).card = Fintype.card F ^ (k - (S ∩ J).card) := by
  classical
  let L := candidates J k (table S f)
  let M := observe S J k
  let p : degreeLT F k := ⟨f, mem_degreeLT.mpr hf⟩
  let e : L ≃ M.ker := {
    toFun g := ⟨⟨g.val, mem_degreeLT.mpr ((mem_true S J f _).mp g.property).1⟩ - p, by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact funext fun a ↦ ((mem_true S J f _).mp g.property).2 a.val a.property⟩
    invFun v := ⟨(v.val + p).val, (mem_true ..).mpr ⟨mem_degreeLT.mp (v.val + p).property, by
      intro a ha
      have h := congrFun (LinearMap.mem_ker.mp v.property) ⟨a, ha⟩
      change v.val.val.eval a = 0 at h
      change (v.val.val + f).eval a = f.eval a
      rw [eval_add, h, zero_add]⟩⟩
    left_inv g := Subtype.ext (by change (g.val - f) + f = g.val; abel)
    right_inv v := Subtype.ext (by apply Subtype.ext; change v.val.val + f - f = v.val.val; abel) }
  change L.card = _
  rw [← Fintype.card_coe, Fintype.card_eq_nat_card, Nat.card_congr e,
    Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, (ranks S J k).2]

/-- **Explicit ambiguity below threshold.**
Over a field $F$, if $|S∩J|<k$ and $f$ has degree below $k$, adding $\prod_{a∈S∩J}(X-a)$ produces
a different polynomial of degree below $k$. Both partial tables give exactly the same option at
every queried point, including erasures. Thus the obstruction is to identification from those
data, not just to the chosen interpolation algorithm.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Lemma 21.2.1, p. 409, states $(t-k)$-completeness and efficient implementation for
equal-size sets; the explicit converse here permits unequal sets. -/
public theorem ambiguity_witness (S J : Finset F) (f : F[X]) (hf : f.degree < k)
    (h : (S ∩ J).card < k) :
    let g := f + ∏ a ∈ S ∩ J, (X - C a)
    g ≠ f ∧ g.degree < k ∧ ∀ a ∈ J, table S g a = table S f a := by
  intro g
  let T := S ∩ J
  let Z := ∏ a ∈ T, (X - C a)
  have hm : Z.Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hd : Z.degree = ↑T.card := by simp [Z, degree_prod]
  refine ⟨fun he ↦ hm.ne_zero (by simpa only [g, add_eq_left] using he),
    (degree_add_le f Z).trans_lt (max_lt hf (hd ▸ (by exact_mod_cast h))), ?_⟩
  intro a ha
  by_cases hs : a ∈ S
  · have hz : Z.eval a = 0 := by
      rw [show Z = _ from rfl, eval_prod]; exact prod_eq_zero (mem_inter.mpr ⟨hs, ha⟩) (by simp)
    change table S (f + Z) a = _
    simp only [table, ite_eq_left hs, eval_add, hz, add_zero]
  · simp [table, hs]

/-- **Identification if and only if enough nodes coincide.** For any finite field and any two
finite node sets, the list compatible with the stored degree-below-$k$ message $f$ is the
singleton $\{f\}$ precisely when at least $k$ nodes are common. At equal set size $t$ with
$k≤t$ this is the $t-k$ erasure boundary, including equality.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409, give $(t-k)$-completeness and efficient
implementation for equal-size sets; here the equivalence follows from the finite fiber analysis.
-/
public theorem singleton_iff [Fintype F] (S J : Finset F) (f : F[X]) (hf : f.degree < k) :
    candidates J k (table S f) = {f} ↔ k ≤ (S ∩ J).card := by
  constructor
  · intro h
    have hc := fiber_card S J f hf
    rw [h, card_singleton] at hc
    by_contra hn
    exact (one_lt_pow₀ Fintype.one_lt_card (Nat.sub_ne_zero_of_lt (lt_of_not_ge hn))).ne hc
  · intro h; ext g; rw [mem_true, mem_singleton]
    exact ⟨fun ⟨hg, he⟩ ↦ agree_eq (hg.trans_le (by exact_mod_cast h))
      (hf.trans_le (by exact_mod_cast h)) he, fun he ↦ by subst g; exact ⟨hf, fun _ _ ↦ rfl⟩⟩

/-- **All partial data below or at threshold are attainable.** In a finite field of order
$q$, take any partial table and query set $J$, and let $u$ be the number of present entries
on $J$. If $u≤k$, exactly $q^{k-u}$ polynomials of degree below $k$ match those entries;
the table need not have been produced by a polynomial. Here $k-u$ does not truncate.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409. The book states efficient $(t-k)$-complete
recovery on equal-size sets; this count for arbitrary partial labels below the threshold is
proved here by interpolation and rank-nullity. -/
public theorem partial_fiber [Fintype F] (J : Finset F) (v : F → Option F) (k : ℕ) :
    let T := J.filter fun a ↦ (v a).isSome
    T.card ≤ k → (candidates J k v).card = Fintype.card F ^ (k - T.card) := by
  intro T ht
  let p := interpolate T id fun a ↦ (v a).getD 0
  have hp : p.degree < k := (degree_interpolate_lt _ Function.injective_id.injOn).trans_le
    (by exact_mod_cast ht)
  have hT : T ∩ J = T := inter_eq_left.mpr (filter_subset ..)
  have he : candidates J k v = candidates J k (table T p) := by
    ext g; rw [mem_cand, mem_true, hT]; apply and_congr_right; intro _
    apply forall_congr'; intro a; apply forall_congr'; intro ha
    have e : p.eval a = (v a).getD 0 := eval_interpolate_at_node (v := id) _
      Function.injective_id.injOn ha
    have hv := (mem_filter.mp ha).2
    cases h : v a with
    | none => simp only [h, Option.isSome_none, Bool.false_eq_true] at hv
    | some z => simp only [e, h, Option.getD_some, Option.some.injEq]; exact eq_comm
  rw [he, fiber_card T J p hp, hT]

end Cslib.CodingTheory.OverlapEvaluation
