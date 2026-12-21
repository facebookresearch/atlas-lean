/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-!
# Message locality by splitting an evaluation parity

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, Eqs. (19.1)–(19.4), pp. 381–383; the book constructs a message-local code
over F_q for n>k≥r>0 and q≥n; here a systematic evaluation parity is split, with g≥0 imposing
n=k+g+⌈k/r⌉ and distance at least two. -/

public section

namespace Cslib.CodingTheory.MessageParitySplitting

open Finset Polynomial Module LinearCode

variable {F : Type*} [Field F] {k g r : ℕ}

local notation "Old" => (Fin k ⊕ Fin g) ⊕ Unit
local notation "Pos" => (Fin k ⊕ Fin g) ⊕ Fin (k ⌈/⌉ r)

/-- **Message block index.** Number $k$ message coordinates starting at zero and fix an integer
block width $r>0$. The index of coordinate $i<k$ in the list of $\lceil k/r\rceil$ consecutive
blocks is $\lfloor i/r\rfloor$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, pp. 381–383; the proof partitions message coordinates into consecutive
groups of at most r; here the zero-based group number is ⌊i/r⌋ for every positive width r. -/
@[expose] def groupOf (hr : 0 < r) (i : Fin k) : Fin (k ⌈/⌉ r) :=
  ⟨i.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (by
    rw [mul_comm]; exact i.isLt.trans_le ((ceilDiv_le_iff_le_mul hr).mp le_rfl))⟩

private abbrev block (hr : 0 < r) (b : Fin (k ⌈/⌉ r)) :=
  univ.filter fun i : Fin k ↦ groupOf hr i = b

private theorem block_size (hr : 0 < r) (b : Fin (k ⌈/⌉ r)) : (block hr b).card ≤ r := by
  calc _ ≤ (range r).card := by
         apply card_le_card_of_injOn (fun i : Fin k ↦ i.val % r)
         · exact fun i _ ↦ mem_range.mpr (Nat.mod_lt _ hr)
         · intro i hi j hj he
           have hh := congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
           change i.val/r = j.val/r at hh
           change i.val%r = j.val%r at he
           apply Fin.ext
           have h₁ := Nat.div_add_mod i.val r
           rw [hh, he, Nat.div_add_mod] at h₁
           exact h₁.symm
       _ = r := card_range _

private abbrev node (a : Old ↪ F) (i : Fin k) := a (.inl (.inl i))
private noncomputable abbrev poly (a : Old ↪ F) := Lagrange.interpolate univ (node a)
private noncomputable abbrev coeff (a : Old ↪ F) (i : Fin k) :=
  (Lagrange.basis univ (node a) i).eval (a (.inr ()))

omit [Field F] in
private theorem inj_nodes (a : Old ↪ F) : Function.Injective (node a) :=
  fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj (a.injective h))

private theorem eval_node (a : Old ↪ F) (x : Fin k → F) (i : Fin k) :
    (poly a x).eval (node a i) = x i :=
  Lagrange.eval_interpolate_at_node x (inj_nodes a).injOn (mem_univ _)

private theorem coeff_ne (a : Old ↪ F) (i : Fin k) : coeff a i ≠ 0 := by
  have h (j : Fin k) : a (.inr ()) ≠ node a j := fun he ↦ Sum.inr_ne_inl (a.injective he)
  rw [coeff, Lagrange.eval_basis_not_at_node (mem_univ i) (h i)]
  exact mul_ne_zero (Lagrange.eval_nodal_not_at_node (fun j _ ↦ h j))
    (mul_ne_zero (Lagrange.nodalWeight_ne_zero (inj_nodes a).injOn (mem_univ i))
      (inv_ne_zero (sub_ne_zero.mpr (h i))))

private noncomputable abbrev localCheck (a : Old ↪ F) (hr : 0 < r) (b : Fin (k ⌈/⌉ r)) :
    (Fin k → F) →ₗ[F] F := ∑ j ∈ block hr b, coeff a j • LinearMap.proj j

private lemma local_apply (a : Old ↪ F) (hr : 0 < r) (b : Fin (k ⌈/⌉ r)) (x : Fin k → F) :
    localCheck a hr b x = ∑ j ∈ block hr b, coeff a j * x j := by
  simp only [localCheck, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]

/-- **Split-parity encoder.** For a field $F$, choose distinct nodes for $k$ message entries,
$g$ global checks and one extra evaluation. The three kinds of output are the message itself,
the $g$ interpolation values, and the block contributions to the extra value; $r>0$ is the
block width. In the output index, `inl (inl i)`, `inl (inr j)` and `inr b` tag those kinds.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, Eqs. (19.2)–(19.4), pp. 381–383; the proof splits a full-support check of
a systematic MDS code across the groups; here the encoder uses Lagrange interpolation at
distinct nodes and separates message, global and local slots. -/
noncomputable def encode (a : Old ↪ F) (hr : 0 < r) : (Fin k → F) →ₗ[F] (Pos → F) :=
  LinearMap.pi <| Sum.elim (Sum.elim (fun i ↦ LinearMap.proj i)
    (fun j ↦ (leval (a (.inl (.inr j)))).comp (poly a))) (localCheck a hr)

/-- **Systematic coordinates.** For a field $F$, $k$ message positions, $g$ global checks,
distinct interpolation nodes `a`, and a positive block width $r$, the message entry at $i$
occupies output slot `inl (inl i)` without alteration.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, Eqs. (19.2)–(19.4), pp. 381–383; the proof splits a full-support check of
a systematic MDS code across the groups; here reading the tagged message slot returns its input
symbol unchanged. -/
@[simp] theorem encode_message (a : Old ↪ F) (hr : 0 < r) (x : Fin k → F) (i : Fin k) :
    encode a hr x (.inl (.inl i)) = x i := by simp [encode]

/-- **Message-local code.** Over a field $F$, take $k$ message nodes, $g$ global check nodes and
one extra node, all distinct. For an integer width $r>0$, this linear code is the image of the
systematic interpolation encoder that replaces the extra evaluation by its contributions from
the consecutive message blocks of width at most $r$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, Eqs. (19.2)–(19.4), pp. 381–383; the proof splits a full-support check of
a systematic MDS code across the groups; here the code is the linear image of this interpolation
encoder over any field with the required nodes. -/
@[expose] noncomputable def code (a : Old ↪ F) (hr : 0 < r) : LinearCode F Pos :=
  (encode a hr).range

/-- **Recovery of a message coordinate.** Over a field $F$, choose $k+g+1$ distinct nodes for $k$
messages, $g$ global checks and one evaluation split into local parities. Fix a width $r>0$
and any message index $i<k$. Let $B$ be its consecutive block of at most $r$ indices. The
parity of $B$ and the message symbols in $B$ other than $i$ determine the missing symbol for
every encoded message. These observations use at most $r$ other positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, pp. 381–383; the theorem guarantees recovery of each message symbol from
at most r other symbols; here the repair observations are the block parity and the other entries
in that message block, not a repair set for every check. -/
theorem repair_message (a : Old ↪ F) (hr : 0 < r) (i : Fin k) :
    let B := univ.filter fun j : Fin k ↦ groupOf hr j = groupOf hr i
    (B.erase i).card + 1 ≤ r ∧ ∃ repair : F → (↥(B.erase i) → F) → F, ∀ x : Fin k → F,
      repair (encode a hr x (.inr (groupOf hr i)))
        (fun j ↦ encode a hr x (.inl (.inl j.val))) = x i := by
  intro B
  have hi : i ∈ B := mem_filter.mpr ⟨mem_univ _, rfl⟩
  refine ⟨(card_erase_add_one hi).le.trans (block_size hr (groupOf hr i)),
    fun p y ↦ (p - ∑ j, coeff a j.val * y j) / coeff a i, fun x ↦ ?_⟩
  change (localCheck a hr (groupOf hr i) x - ∑ j : B.erase i, coeff a j.val * x j.val) /
    coeff a i = x i
  rw [local_apply, div_eq_iff (coeff_ne a i)]
  have hsum := add_sum_erase B (fun j ↦ coeff a j * x j) hi
  have hatt := sum_attach (B.erase i) (fun j ↦ coeff a j * x j)
  change ∑ j : B.erase i, coeff a j.val * x j.val = _ at hatt
  rw [hatt]
  linear_combination -hsum

private abbrev wt {α : Type*} [Zero α] [DecidableEq α] (x : α) : ℕ := if x ≠ 0 then 1 else 0

private theorem wt_sum {α : Type*} [Fintype α] [DecidableEq F] (w : α → F) :
    hammingNorm w = ∑ j, wt (w j) := card_filter _ _

private theorem weight_base (a : Old ↪ F) [DecidableEq F] (x : Fin k → F) (hx : x ≠ 0) :
    g+2 ≤ hammingNorm (fun z : Old ↦ (poly a x).eval (a z)) := by
  let w (z : Old) := (poly a x).eval (a z)
  let zeros := univ.filter fun z ↦ w z = 0
  have htot : zeros.card + hammingNorm w = k + g + 1 := by
    simpa only [zeros, hammingNorm, ne_eq, card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit]
      using card_filter_add_card_filter_not (s := (univ : Finset Old)) (fun z ↦ w z = 0)
  have hp := Lagrange.degree_interpolate_lt (s := univ) x (inj_nodes a).injOn
  rw [card_univ, Fintype.card_fin] at hp
  by_contra! hh
  change hammingNorm w < _ at hh
  have hz : k ≤ zeros.card := by omega
  have hpoly := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero zeros a.injective.injOn
    (hp.trans_le (by exact_mod_cast hz)) (fun i hi ↦ (mem_filter.mp hi).2)
  apply hx
  funext i
  rw [← eval_node a x i, hpoly, eval_zero, Pi.zero_apply]

private theorem sum_checks (a : Old ↪ F) (hr : 0 < r) (x : Fin k → F) :
    (∑ b, localCheck a hr b x) = (poly a x).eval (a (.inr ())) := by
  simp only [local_apply, poly, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  rw [sum_fiberwise_of_maps_to (g := groupOf hr) (fun _ _ ↦ mem_univ _) (fun i ↦ coeff a i * x i)]
  apply sum_congr rfl; intro i _; exact mul_comm ..

/-- **Parity coordinates and recombination.** Over a field $F$, take $k$ message nodes, $g$
global nodes and an extra node, all distinct as specified by `a`. For a message $x$ and
width $r>0$, let $p$ interpolate $x$ at its nodes. The global symbols are evaluations of $p$.
Local symbol $b$ sums only the Lagrange contributions from block $b$; adding all local
symbols recovers the single evaluation at the extra node.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, Eqs. (19.2)–(19.4), pp. 381–383; the proof splits a full-support check of
a systematic MDS code across the groups; here the global evaluations and blockwise Lagrange sums
are identified, and summing the local parities restores the extra evaluation. -/
theorem encode_parities (a : Old ↪ F) (hr : 0 < r) (x : Fin k → F) :
    let v (i : Fin k) := a (.inl (.inl i))
    let p := Lagrange.interpolate univ v x
    (∀ j : Fin g, encode a hr x (.inl (.inr j)) = p.eval (a (.inl (.inr j)))) ∧
      (∀ b, encode a hr x (.inr b) = ∑ j ∈ univ.filter (fun j ↦ groupOf hr j = b),
        (Lagrange.basis univ v j).eval (a (.inr ())) * x j) ∧
      (∑ b, encode a hr x (.inr b)) = p.eval (a (.inr ())) :=
  ⟨fun _ ↦ rfl, fun b ↦ local_apply a hr b x, sum_checks a hr x⟩

private theorem weight_lower (a : Old ↪ F) (hr : 0 < r) [DecidableEq F]
    (x : Fin k → F) (hx : x ≠ 0) :
    g+2 ≤ hammingNorm (encode a hr x) := by
  have h := weight_base a x hx
  rw [wt_sum, Fintype.sum_sum_type] at h ⊢
  rw [Fintype.sum_unique (ι := Unit)] at h
  apply h.trans
  apply add_le_add
  · apply le_of_eq; apply sum_congr rfl
    intro j _
    cases j with
    | inl i => exact congrArg wt (eval_node a x i)
    | inr i => rfl
  · change wt ((poly a x).eval (a (.inr ()))) ≤ ∑ b, wt (localCheck a hr b x)
    rw [← sum_checks a hr x]
    by_cases h0 : (∑ b, localCheck a hr b x) = 0
    · rw [h0]; simp only [wt, ne_self_iff_false, ↓reduceIte, Nat.zero_le]
    · obtain ⟨j,hj⟩ : ∃ j, localCheck a hr j x ≠ 0 := by
        by_contra! hz; simp [hz] at h0
      simpa only [wt, ite_eq_left h0, ite_eq_left hj] using
        single_le_sum (f := fun b ↦ wt (localCheck a hr b x)) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)

private theorem weight_single (a : Old ↪ F) (hr : 0 < r) [DecidableEq F] (i : Fin k) :
    hammingNorm (encode a hr (Pi.single i 1)) ≤ g+2 := by
  let x : Fin k → F := Pi.single i (1 : F)
  have hm : ∑ j : Fin k, wt (x j) = 1 := by simp [wt, x, Pi.single_apply]
  have hg : ∑ j : Fin g, wt (encode a hr x (.inl (.inr j))) ≤ g := by
    calc _ ≤ ∑ _j : Fin g, 1 := sum_le_sum fun _ _ ↦ by unfold wt; split <;> omega
         _ = g := by simp
  have hl (b : Fin (k ⌈/⌉ r)) (hb : b ≠ groupOf hr i) : localCheck a hr b x = 0 := by
    rw [local_apply]; apply sum_eq_zero; intro j hj
    have hji : j ≠ i := fun e ↦ hb ((mem_filter.mp hj).2.symm.trans (congrArg (groupOf hr) e))
    simp [x, hji]
  have hlocal : (∑ b, wt (localCheck a hr b x)) ≤ 1 := by
    rw [sum_eq_single (groupOf hr i) (fun b _ hb ↦ by simp [hl b hb, wt]) (by simp)]
    unfold wt; split <;> omega
  rw [wt_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ j, wt (x j)) + (∑ j : Fin g, wt (encode a hr x (.inl (.inr j)))) +
    (∑ b, wt (localCheck a hr b x)) ≤ _
  omega

/-- **Parameters of the split code.** Over a field $F$ choose an integer dimension $k>0$, block
width $r>0$ and number $g\ge0$ of global checks. Take distinct field nodes for the $k$ message
symbols, the $g$ global checks and one evaluation that is split into a parity for each block.
The resulting systematic code has length $k+g+\lceil k/r\rceil$, dimension $k$, and minimum
Hamming distance $g+2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, Eqs. (19.1),(19.3), pp. 381–383; the construction gives a distance lower
bound n−k−⌈k/r⌉+2; here for k,r>0 and g≥0 the interpolation code has exact distance g+2,
dimension k and length k+g+⌈k/r⌉. -/
theorem parameters (a : Old ↪ F) (hk : 0 < k) (hr : 0 < r) [DecidableEq F] :
    Fintype.card Pos = k + g + (k ⌈/⌉ r) ∧ finrank F (code a hr) = k ∧
      (code a hr).minDist = g + 2 := by
  refine ⟨by simp, ?_, ?_⟩
  · have inj : Function.Injective (encode a hr) := fun x y he ↦
      funext fun i ↦ congrFun he (.inl (.inl i))
    exact (LinearMap.finrank_range_of_inj inj).trans (by simp)
  · rw [minDist_eq_minWeight]
    apply le_antisymm
    · let i : Fin k := ⟨0,hk⟩
      have hm : encode a hr (Pi.single i 1) ∈ code a hr := ⟨_,rfl⟩
      have hn : encode a hr (Pi.single i 1) ≠ 0 := by
        intro h
        have ht := congrFun h (.inl (.inl i))
        change (Pi.single i 1 : Fin k → F) i = 0 at ht
        rw [Pi.single_eq_same] at ht
        exact (one_ne_zero : (1 : F) ≠ 0) ht
      exact (minWeight_le hm hn).trans (by exact_mod_cast weight_single a hr i)
    · apply le_minWeight_iff.mpr
      rintro w ⟨x,rfl⟩ hn
      exact_mod_cast weight_lower a hr x (fun hz ↦ hn (hz ▸ map_zero _))

/-- **Interpolation nodes at a specified length.** For natural numbers $n,k,r$ with $k>0$, $r>0$,
and $k+\lceil k/r\rceil\le n$, take a finite set $F$ of at least $n$ elements. Enumeration gives
distinct nodes for $k$ message positions, $g=\max\{n-(k+\lceil k/r\rceil),0\}$ global checks
and one extra evaluation.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, pp. 381–383; the book assumes a finite field of size q≥n; here even a
finite set of size ≥n supplies k+g+1 distinct nodes when k>0 and n≥k+⌈k/r⌉. -/
noncomputable def nodesAtLength (F : Type*) [Fintype F] (n k r : ℕ)
    (hk : 0 < k) (hr : 0 < r) (hn : k + (k ⌈/⌉ r) ≤ n) (hq : n ≤ Fintype.card F) :
    ((Fin k ⊕ Fin (n - (k + (k ⌈/⌉ r)))) ⊕ Unit) ↪ F := by
  let I := (Fin k ⊕ Fin (n - (k + (k ⌈/⌉ r)))) ⊕ Unit
  have hblocks : 0 < k ⌈/⌉ r := by
    by_contra! h
    have hz : k ⌈/⌉ r = 0 := by omega
    have := (ceilDiv_le_iff_le_mul hr).mp (show k ⌈/⌉ r ≤ 0 from hz.le)
    simp_all
  have hI : Fintype.card I ≤ Fintype.card F := by
    simp only [I, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit]; omega
  exact (Fintype.equivFin I).toEmbedding.trans
    ((Fin.castLEEmb hI).trans (Fintype.equivFin F).symm.toEmbedding)

/-- **Realization of a specified length.** Let $F$ be a finite field with at least $n$ elements.
Choose natural numbers $k,r>0$ with $k+\lceil k/r\rceil\le n$. Split the extra interpolation
parity into one local check per consecutive message block of width at most $r$. The resulting
code has length $n$, dimension $k$, and minimum distance $\max\{n-(k+\lceil k/r\rceil),0\}+2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§19.3, Theorem 19.3.1, pp. 381–383; the book assumes a finite field of size q≥n; here the
evaluation construction realizes the specified length for k,r>0 and n≥k+⌈k/r⌉, with exact
distance n−k−⌈k/r⌉+2. -/
theorem parameters_at_length (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k r : ℕ)
    (hk : 0 < k) (hr : 0 < r) (hn : k + (k ⌈/⌉ r) ≤ n) (hq : n ≤ Fintype.card F) :
    let g := n - (k + (k ⌈/⌉ r))
    let C := code (nodesAtLength F n k r hk hr hn hq) hr
    Fintype.card ((Fin k ⊕ Fin g) ⊕ Fin (k ⌈/⌉ r)) = n ∧ finrank F C = k ∧
      C.minDist = (g + 2 : ℕ) := by
  obtain ⟨hlen, hdim, hdist⟩ := parameters (nodesAtLength F n k r hk hr hn hq) hk hr
  exact ⟨hlen.trans (by omega), hdim, by exact_mod_cast hdist⟩

end Cslib.CodingTheory.MessageParitySplitting
