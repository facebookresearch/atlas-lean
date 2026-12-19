/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import CSLibExt.Coding.ErasureListWeights
public import MathlibExt.InformationTheory.HammingBallVolume
public import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

/-!
# List decoding arbitrary erasures with a random linear generator

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise asks for existence of a linear erasure-list code at
a rate expressed in terms of the erasure fraction, list cap and a positive slack. Here a finite
count of uniform generator matrices bounds large message fibers for all masks and accounts
separately for rank loss. -/

public section

namespace Cslib.CodingTheory.LinearErasureListEnsemble

open Finset Matrix Module LinearCode Real

variable {F : Type*} [Field F] {k n : ℕ}

/-- **Visible part of a linear encoder.** For a $k\times n$ generator over a field $F$ and a
set $S$ of visible output positions, this linear map sends $x\in F^k$ to the restriction of
$xG$ to $S$. No rank hypothesis is imposed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise varies the set of unerased coordinates. Here the
visible encoder is defined by restricting xG to the chosen positions; the matrix need not have
full rank. -/
def visible (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :=
  (LinearMap.funLeft F F (Subtype.val : S → Fin n)).comp G.vecMulLinear

variable [Fintype F] [DecidableEq F]

/-- **List of compatible messages.** For a finite field, a $k\times n$ generator, and symbols
$y:S\to F$ on a given visible set, retain every input whose image agrees with $y$ on $S$.
This counts messages, so collisions of a noninjective encoder are not silently discarded.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise asks for a codeword-list bound at every admissible
erasure pattern. Here the fiber contains all compatible input messages, including distinct
messages that collide before full rank is established. -/
def fiber (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) (y : S → F) :=
  univ.filter fun x ↦ visible G S x = y

/-- **Size of an attained visible fiber.** For any finite field of order $q$, generator $G$,
visible set $S$, and input $x$, the list with the same visible symbols as $x$ has exactly
$q^d$ elements, where $d$ is the dimension of the kernel of the visible map. Translation by
$x$ identifies this list with the zero fiber; unattained assignments have an empty list.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise asks for an existence bound on erasure lists. Here
every attained fiber of a fixed visible linear map has size q^d for visible kernel dimension d,
by translation of the zero fiber; unattained observations have no compatible inputs. -/
theorem card_fiber_at (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) (x : Fin k → F) :
    (fiber G S (visible G S x)).card = Fintype.card F ^ finrank F (visible G S).ker := by
  classical
  rw [fiber, ← Fintype.card_subtype, ← Module.card_eq_pow_finrank]
  exact Fintype.card_congr ((visible G S).toAddMonoidHom.fiberEquivKer x)

/-- **Generators with an oversized erasure list.** For a finite field of order $q$, record
those $k\times n$ generators for which some set of $s$ visible symbols admits at least $q^j$
messages. This is an adversarial choice of positions and symbols; only the matrix is random.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise asks about adversarial erasures for a linear code.
Here the bad event for a uniform generator is defined by an existential choice of s visible
positions and an observation with at least q^j preimages. -/
def bad (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n s j : ℕ) :=
  univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ ∃ S : Finset (Fin n), S.card = s ∧
    ∃ y : S → F, Fintype.card F ^ j ≤ (fiber G S y).card

private theorem witness {G : Matrix (Fin k) (Fin n) F} {S : Finset (Fin n)} {y : S → F} {j : ℕ}
    (h : Fintype.card F ^ j ≤ (fiber G S y).card) :
    ∃ v : Fin j → Fin k → F, LinearIndependent F v ∧ ∀ b, visible G S (v b) = 0 := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp ((pow_pos Fintype.card_pos _).trans_le h)
  rw [← (mem_filter.mp hx).2, card_fiber_at] at h
  have hj := (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h
  let K := (visible G S).ker
  let B := finBasis F K
  let v (b : Fin j) : K := B (Fin.castLE hj b)
  have hi : LinearIndependent F v := B.linearIndependent.comp _ (Fin.castLE_injective hj)
  exact ⟨fun b ↦ (v b).val, hi.map' K.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective),
    fun b ↦ (v b).property⟩

private def trapped {j : ℕ} (v : Fin j → Fin k → F) (S : Finset (Fin n)) :=
  univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ ∀ b, visible G S (v b) = 0

private theorem trapped_ratio {j : ℕ} (v : Fin j → Fin k → F) (hi : LinearIndependent F v)
    (S : Finset (Fin n)) : ((trapped v S).card : ℝ) / Fintype.card (Matrix (Fin k) (Fin n) F) =
      1 / (Fintype.card F : ℝ) ^ (S.card * j) := by
  classical
  let L : Matrix (Fin k) (Fin n) F →+ (Fin j → S → F) :=
    { toFun := fun G b ↦ visible G S (v b), map_zero' := by ext; simp [visible],
      map_add' := fun A B ↦ by ext; simp [visible] }
  have onto : Function.Surjective L := by
    intro y
    let Y (b : Fin j) (i : Fin n) := if hi : i ∈ S then y b ⟨i,hi⟩ else 0
    let B := Basis.span hi
    let f := B.constr F Y
    obtain ⟨g, hg⟩ := f.exists_extend
    have hgv (b : Fin j) : g (v b) = Y b := by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, B, Basis.coe_span_apply, f,
        Basis.constr_basis] using LinearMap.congr_fun hg (B b)
    refine ⟨(LinearMap.toMatrix' g)ᵀ, funext fun b ↦ funext fun i ↦ ?_⟩
    change (v b ᵥ* (LinearMap.toMatrix' g)ᵀ) i = _
    simp [vecMul_transpose, LinearMap.toMatrix'_mulVec, hgv, Y]
  let a := Fintype.card L.ker
  have fib (y : Fin j → S → F) : Fintype.card {G // L G = y} = a :=
    Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective onto y)
  have tot : Fintype.card (Matrix (Fin k) (Fin n) F) = Fintype.card F ^ (S.card * j) * a := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv L), Fintype.card_sigma]; simp [fib, pow_mul]
  have he : trapped v S = univ.filter (fun G ↦ L G = 0) := by
    apply filter_congr; intro G _; exact ⟨fun h ↦ funext h, fun h b ↦ congrFun h b⟩
  rw [he, ← Fintype.card_subtype, fib, tot]; push_cast
  have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := L.ker))
  field_simp

/-- **Uniform generator bound without a union over visible symbols.**
For a finite field $F$ with $q=|F|$, draw a uniform $k\times n$ matrix. The probability that some
$s$-coordinate projection has a fiber of size at least $q^j$ is at most $\binom ns q^{kj}/q^{sj}$.
Only the mask and an independent $j$-tuple annihilated on that mask are enumerated. At $j=1$ this
tests unique recovery.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise asks for a rate of existence, not a finite failure
probability. Here counting masks and independent kernel witnesses bounds the uniform matrix
failure fraction by binom(n,s)q^(kj−sj), without counting visible symbol assignments separately.
-/
theorem bad_fraction_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n s j : ℕ) :
    ((bad F k n s j).card : ℝ) / Fintype.card (Matrix (Fin k) (Fin n) F) ≤
      n.choose s * (Fintype.card F : ℝ) ^ (k * j) / (Fintype.card F : ℝ) ^ (s * j) := by
  classical
  let V := univ.filter (fun v : Fin j → Fin k → F ↦ LinearIndependent F v)
  let masks := (univ : Finset (Fin n)).powersetCard s
  let q := Fintype.card F
  let d := Fintype.card (Matrix (Fin k) (Fin n) F)
  have sub : bad F k n s j ⊆ masks.biUnion fun S ↦ V.biUnion fun v ↦ trapped v S := by
    intro G hG
    obtain ⟨S,hs,y,hy⟩ := (mem_filter.mp hG).2
    obtain ⟨v,hi,hv⟩ := witness hy
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, mem_biUnion.mpr
      ⟨v, mem_filter.mpr ⟨mem_univ _,hi⟩, mem_filter.mpr ⟨mem_univ _,hv⟩⟩⟩
  have hc : (bad F k n s j).card ≤ ∑ S ∈ masks, ∑ v ∈ V, (trapped v S).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg d)).trans
  simp only [Nat.cast_sum]; simp_rw [sum_div]
  have h (S : Finset (Fin n)) (hS : S ∈ masks) (v : Fin j → Fin k → F) (hv : v ∈ V) :
      ((trapped v S).card : ℝ) / d = 1 / (q : ℝ) ^ (s * j) := by
    rw [trapped_ratio _ (mem_filter.mp hv).2, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl fun S hS ↦ sum_congr rfl fun v hv ↦ h S hS v hv]
  have hV : (V.card : ℝ) ≤ (q : ℝ) ^ (k * j) := by
    exact_mod_cast (card_le_univ V).trans_eq (by simp [q,pow_mul])
  simp only [sum_const, nsmul_eq_mul, masks, card_powersetCard, card_univ, Fintype.card_fin]
  rw [← mul_assoc, mul_one_div]; gcongr

/-- **Impossible list threshold above the input dimension.** Over a finite field of size $q$,
a $k\times n$ generator has only $q^k$ inputs. For $j>k$, no choice of $s$ visible positions
or their values produces a list of $q^j$ messages, irrespective of rank.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise concerns a target list cap. Here the event of a
q^j-sized message fiber is proved empty for j>k, since even the full message space has only q^k
elements. -/
theorem bad_empty_of_dimension_lt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n s : ℕ) {k j : ℕ} (hkj : k < j) : bad F k n s j = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro G hG
  obtain ⟨S, _, y, hy⟩ := (mem_filter.mp hG).2
  have hmax : (fiber G S y).card ≤ Fintype.card F ^ k := by
    simpa using (card_le_univ (fiber G S y))
  exact (Nat.pow_lt_pow_right Fintype.one_lt_card hkj).not_ge (hy.trans hmax)

private theorem fiber_le {G : Matrix (Fin k) (Fin n) F} {s j : ℕ} (hG : G ∉ bad F k n s (j + 1))
    (S : Finset (Fin n)) (hs : S.card = s) (y : S → F) :
    (fiber G S y).card ≤ Fintype.card F ^ j := by
  rcases (fiber G S y).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · simp [h]
  · have hlt : (fiber G S y).card < Fintype.card F ^ (j + 1) := by
      by_contra! hl; exact hG (mem_filter.mpr ⟨mem_univ _, S, hs, y, hl⟩)
    rw [← (mem_filter.mp hx).2, card_fiber_at] at hlt ⊢
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.lt_succ_iff.mp
      ((Nat.pow_lt_pow_iff_right Fintype.one_lt_card).mp hlt))

private theorem rank_of_good {G : Matrix (Fin k) (Fin n) F} (hg : G ∉ bad F k n n 1) :
    finrank F (ofGenerator G) = k := by
  have hinj : Function.Injective G.vecMulLinear := by
    intro x y hxy
    let S := (univ : Finset (Fin n))
    have he : visible G S x = visible G S y := congrArg (fun z : Fin n → F ↦ fun i : S ↦ z i) hxy
    have h := fiber_le (j := 0) hg S (by simp [S]) (visible G S y)
    rw [pow_zero] at h
    exact card_le_one_iff.mp h (mem_filter.mpr ⟨mem_univ _,he⟩) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  change finrank F G.vecMulLinear.range = k
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem joint_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n s j : ℕ) :
    (((bad F k n s j ∪ bad F k n n 1).card : ℝ) / Fintype.card (Matrix (Fin k) (Fin n) F)) ≤
      n.choose s * (Fintype.card F : ℝ) ^ (k*j) / (Fintype.card F : ℝ) ^ (s*j) +
        (Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ n := by
  let D := Fintype.card (Matrix (Fin k) (Fin n) F)
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le ..)) (Nat.cast_nonneg D)).trans
  rw [Nat.cast_add, add_div]
  exact add_le_add (bad_fraction_le F k n s j) (by simpa using bad_fraction_le F k n n 1)

/-- **Existence at full input dimension.** Over a finite field of order $q$, fix natural
parameters $n,k,s,d$ and set $j=d+1$. When $\binom ns q^{kj}/q^{sj}+q^k/q^n<1$, some
$k$-dimensional length-$n$ code has at most $q^d$ compatible messages for every observation
on at least $s$ visible positions. For $s>n$ there are no such observations.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise asks for linear erasure-list codes at its
entropy-based rate. Here the finite sum binom(n,s)q^(kj−sj)+q^(k−n)<1, j=d+1, suffices for a
full-rank encoder with at most q^d words compatible with any observation on at least s
positions. -/
theorem exists_full_rank (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n s d : ℕ)
    (h : n.choose s * (Fintype.card F : ℝ) ^ (k * (d + 1)) /
      (Fintype.card F : ℝ) ^ (s * (d + 1)) +
      (Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ n < 1) :
    ∃ G : Matrix (Fin k) (Fin n) F, finrank F (ofGenerator G) = k ∧
      ∀ S : Finset (Fin n), s ≤ S.card → ∀ y : S → F, (fiber G S y).card ≤ Fintype.card F ^ d := by
  let B := bad F k n s (d + 1) ∪ bad F k n n 1
  let D := Fintype.card (Matrix (Fin k) (Fin n) F)
  have hB : (B.card : ℝ) / D < 1 := (joint_le F k n s (d + 1)).trans_lt h
  have hc : B.card < (univ : Finset (Matrix (Fin k) (Fin n) F)).card := by
    rw [card_univ]
    exact_mod_cast (div_lt_one (show (0 : ℝ) < D from Nat.cast_pos.mpr Fintype.card_pos)).mp hB
  obtain ⟨G, _, hG⟩ := exists_mem_notMem_of_card_lt_card hc
  have hg := not_or.mp (mt mem_union.mpr hG)
  refine ⟨G, rank_of_good hg.2, fun S hS y ↦ ?_⟩
  obtain ⟨T,hTS,ht⟩ := exists_subset_card_eq hS
  apply (card_le_card (t := fiber G T (fun i ↦ y ⟨i,hTS i.property⟩)) ?_).trans
    (fiber_le hg.1 _ ht _)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, funext fun i ↦ congrFun (mem_filter.mp hx).2 ⟨i,hTS i.property⟩⟩

/-- **Erasure list decodability at full input dimension.** Over a finite field of order $q$, fix
natural parameters $n,k,s,d$ with $s\le n$ and set $j=d+1$. When
$\binom ns q^{kj}/q^{sj}+q^k/q^n<1$, some $k\times n$ generator $G$ spans a $k$-dimensional code
that is erasure-list decodable with erasure budget $n-s$ and list size $q^d$: after deleting any
set of at most $n-s$ positions, every assignment to the remaining positions agrees with at most
$q^d$ codewords.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise asks for linear erasure-list codes at its
entropy-based rate. Here the finite condition binom(n,s)q^(kj−sj)+q^(k−n)<1, j=d+1, is derived to
give a full-rank generator whose code has lists of at most q^d codewords after at most n−s
erasures. -/
theorem exists_erasureListDecodable (F : Type*) [Field F] [Fintype F] (k n s d : ℕ) (hs : s ≤ n)
    (h : n.choose s * (Fintype.card F : ℝ) ^ (k * (d + 1)) /
      (Fintype.card F : ℝ) ^ (s * (d + 1)) +
      (Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ n < 1) :
    ∃ G : Matrix (Fin k) (Fin n) F, finrank F (ofGenerator G) = k ∧
      IsErasureListDecodable (ofGenerator G) (n - s) (Fintype.card F ^ d) := by
  classical
  obtain ⟨G, hk, hG⟩ := exists_full_rank F k n s d h
  refine ⟨G, hk, fun E hE y ↦ ?_⟩
  dsimp only
  rw [Fintype.card_eq_nat_card]
  let S : Finset (Fin n) := Eᶜ
  have hS : s ≤ S.card := by rw [card_compl, Fintype.card_fin]; omega
  let y' : S → F := fun i ↦ y ⟨i.val, mem_compl.mp i.property⟩
  let W := {x : ofGenerator G // (fun i : {i // i ∉ E} ↦ x.val i.val) = y}
  have hmem (x : W) : x.val.property.choose ∈ fiber G S y' := by
    refine mem_filter.mpr ⟨mem_univ _, funext fun i ↦ ?_⟩
    have hx : G.vecMulLinear x.val.property.choose = x.val.val := x.val.property.choose_spec
    have hy := congrFun x.property ⟨i.val, mem_compl.mp i.property⟩
    simp only [visible, LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply, hx]
    exact hy
  let g : W → fiber G S y' := fun x ↦ ⟨x.val.property.choose, hmem x⟩
  have hg : Function.Injective g := by
    intro x x' hxx
    have he : x.val.property.choose = x'.val.property.choose := congrArg Subtype.val hxx
    have hx : G.vecMulLinear x.val.property.choose = x.val.val := x.val.property.choose_spec
    have hx' : G.vecMulLinear x'.val.property.choose = x'.val.val := x'.val.property.choose_spec
    exact Subtype.ext (Subtype.ext (hx.symm.trans (he ▸ hx')))
  calc Nat.card W ≤ Nat.card (fiber G S y') := Nat.card_le_card_of_injective g hg
    _ = (fiber G S y').card := Nat.card_eq_finsetCard _
    _ ≤ _ := hG S hS y'

private theorem choose_bound {n s : ℕ} (hn : 0 < n) (hs : s ≤ n) :
    (n.choose s : ℝ) ≤ exp (n * binEntropy ((s : ℝ) / n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have small (a : ℕ) (ha : 2 * a ≤ n) : (n.choose a : ℝ) ≤ exp (n * binEntropy ((a : ℝ) / n)) := by
    have hhalf : (a : ℝ) / n ≤ 1 - 1 / 2 := (div_le_iff₀ hn').mpr (by
      have : 2 * (a : ℝ) ≤ n := by exact_mod_cast ha
      linarith)
    have hsum := single_le_sum (f := fun b ↦ n.choose b) (fun _ _ ↦ Nat.zero_le _)
      (show a ∈ range (a + 1) by simp)
    have hv := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
      (q := 2) (n := n) (e := a) (by decide) (div_nonneg (Nat.cast_nonneg a) hn'.le)
      (by exact_mod_cast hhalf) (by rw [div_mul_cancel₀ _ hn'.ne'])
    exact (Nat.cast_le.mpr hsum).trans (by simpa using hv)
  by_cases h : 2 * s ≤ n
  · exact small s h
  · have he : ((n - s : ℕ) : ℝ) / n = 1 - (s : ℝ) / n := by
      rw [Nat.cast_sub hs, sub_div, div_self hn'.ne']
    simpa only [Nat.choose_symm hs, he, binEntropy_one_sub] using small (n - s) (by omega)

/-- **Strict rate gap gives exponential reliability against arbitrary erasures.** Take a
uniform $k\times n$ generator over a finite field of size $q$, $n>0$, $s\le n$ visible positions
and $j\ge1$. Write $r=s/n$ and let $h(r)$ denote binary entropy in nats. If
$k/n+h(r)/(j\ln q)+\gamma\le r$ with $\gamma>0$, the probability of a message list of size
at least $q^j$ on any such mask or of rank loss is at most $2q^{-\gamma n}$. The displayed rate
condition is multiplied by $n$; positions are not sampled.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.14(3), p. 156; The exercise gives a rate target using q-ary entropy and
J=⌈log_q(L+1)⌉. Here a separate finite sufficient condition, k/n+h(s/n)/(j ln q)+γ≤s/n with
binary entropy h in nats, bounds large-list or rank failure by 2q^(−γn). -/
theorem entropy_joint_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k n s j : ℕ} (hn : 0 < n) (hs : s ≤ n) (hj : 0 < j) {γ : ℝ} (hγ : 0 < γ)
    (hg : k + n * binEntropy ((s : ℝ) / n) / (j * log (Fintype.card F)) + γ * n ≤ s) :
    ((bad F k n s j ∪ bad F k n n 1).card : ℝ) / Fintype.card (Matrix (Fin k) (Fin n) F) ≤
      2 * (Fintype.card F : ℝ) ^ (-(γ * n)) := by
  let q : ℝ := Fintype.card F
  let H := binEntropy ((s : ℝ) / n)
  have hq : 1 < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hl := log_pos hq
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hH : 0 ≤ H := binEntropy_nonneg (by positivity) ((div_le_one hn').mpr (by exact_mod_cast hs))
  have hden : 0 < (j : ℝ) * log q := mul_pos (zero_lt_one.trans_le hj') hl
  change k + n * H / (j * log q) + γ * n ≤ s at hg
  have hmult := mul_le_mul_of_nonneg_right hg hden.le
  have hcancel := div_mul_cancel₀ ((n : ℝ) * H) hden.ne'
  have hkj : (k * j : ℕ) * log q + n * H - (s * j : ℕ) * log q ≤ -(γ * n) * log q := by
    push_cast
    nlinarith only [hmult, hcancel, mul_nonneg (sub_nonneg.mpr hj')
      (mul_nonneg (mul_nonneg hγ.le hn'.le) hl.le)]
  have hk : (k : ℝ) + γ * n ≤ n := by
    have : (s : ℝ) ≤ n := by exact_mod_cast hs
    linarith [div_nonneg (mul_nonneg hn'.le hH) hden.le]
  have hp (a : ℕ) : exp (a * log q) = q ^ a := by rw [exp_nat_mul, exp_log (zero_lt_one.trans hq)]
  apply (joint_le F k n s j).trans
  rw [two_mul]
  apply add_le_add
  · calc _ ≤ exp (n * H) * q ^ (k * j) / q ^ (s * j) := by
           gcongr; exact choose_bound hn hs
         _ = exp ((k * j : ℕ) * log q + n * H - (s * j : ℕ) * log q) := by
           rw [exp_sub, exp_add, hp, hp, mul_comm]
         _ ≤ _ := by rw [rpow_def_of_pos (zero_lt_one.trans hq)]; apply exp_le_exp.mpr; linarith
  · change q ^ k / q ^ n ≤ q ^ (-(γ * n))
    rw [← hp, ← hp, ← exp_sub, rpow_def_of_pos (zero_lt_one.trans hq)]
    apply exp_le_exp.mpr; nlinarith only [mul_le_mul_of_nonneg_right hk hl.le]

end Cslib.CodingTheory.LinearErasureListEnsemble
