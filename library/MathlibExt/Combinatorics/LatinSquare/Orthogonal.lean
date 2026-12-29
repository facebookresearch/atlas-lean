/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.FieldTheory.Finite.GaloisField
import MathlibExt.InformationTheory.PairwiseSeedAtoms

/-!
# Mutually orthogonal Latin squares

The order bounds below use the row and column permutations of a Latin square and the
ordered-pair convention for orthogonality of Mann's product criterion. The field input to
MacNeish's bound is the pairwise uniform array of `InformationTheory.PairwiseSeedAtoms`.
-/

open Function

/-- **Mutually orthogonal Latin squares.** Let $I$ index a family of arrays $L_i$ with rows,
columns and symbols in the same set $X$. Each row and each column of each array is a
bijection of $X$. For any two distinct indices $i,j$, the map sending a cell $(x,y)$ to
$(L_i(x,y),L_j(x,y))$ is a bijection of $X^2$. No finiteness or nonemptiness is required.
For fewer than two indices the pair condition is vacuous.

Source: R. C. Bose, *On the application of the properties of Galois fields to the problem of
construction of hyper-Graeco-Latin squares*, Sankhyā 3 (1938). The definition here also
allows infinite sets. -/
public structure IsMOLS {ι α : Type*} (L : ι → α → α → α) : Prop where
  row : ∀ i x, Bijective (L i x)
  col : ∀ i y, Bijective (fun x => L i x y)
  orthogonal : ∀ ⦃i j⦄, i ≠ j → Bijective (fun p : α × α => (L i p.1 p.2, L j p.1 p.2))

namespace IsMOLS

/-- **Upper bound for mutually orthogonal Latin squares.** Let $X$ have $n ≥ 2$ elements.
If a finite family of Latin squares on $X$ has every two different indices orthogonal,
then its number of indices is at most $n-1$. This includes the empty family.

Source: R. C. Bose, *On the application of the properties of Galois fields to the problem of
construction of hyper-Graeco-Latin squares*, Sankhyā 3 (1938). -/
public theorem card_le {ι α : Type*} [Fintype ι] [Fintype α] [Nontrivial α]
    {L : ι → α → α → α} (h : IsMOLS L) : Fintype.card ι ≤ Fintype.card α - 1 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  -- Match the entry of cell (b,a) in row a of each square.
  choose c hc using fun i => (h.row i a).2 (L i b a)
  have avoid (i) : c i ≠ a := by
    intro e
    exact hab ((h.col i a).1 (e ▸ hc i))
  have inj : Injective c := by
    intro i j e
    by_contra hij
    have he : (a, c i) = (b, a) :=
      (h.orthogonal hij).1 (Prod.ext (hc i) (by change L j a (c i) = _; rw [e, hc]))
    exact hab (congrArg Prod.fst he)
  let f : ι ↪ {x // x ≠ a} := ⟨fun i => ⟨c i, avoid i⟩, fun _ _ e => inj (congrArg Subtype.val e)⟩
  have hc' := Fintype.card_congr (Equiv.optionSubtypeNe a)
  rw [Fintype.card_option] at hc'
  rw [← hc', Nat.add_sub_cancel]
  exact Fintype.card_le_of_embedding f

private theorem macNeish_factor (F : Type) [Field F] [Fintype F] {k : ℕ}
    (hk : k ≤ Fintype.card F - 1) : ∃ L : Fin k → F → F → F, IsMOLS L := by
  classical
  obtain ⟨a⟩ := Embedding.nonempty_of_card_le (α := Fin k) (β := Fˣ)
    (by rwa [Fintype.card_fin, Fintype.card_units])
  refine ⟨fun i x y => x * (a i : F) + y, ?_, ?_, ?_⟩
  · exact fun i x => (Equiv.addLeft (x * (a i : F))).bijective
  · exact fun i y => (Equiv.addRight y).bijective.comp (Units.mulRight (a i)).bijective
  · intro i j hij
    apply Finite.surjective_iff_bijective.mp
    rintro ⟨u, v⟩
    -- Every prescribed pair has positive mass in the finite-field array.
    have h := (InformationTheory.PairwiseSeedAtoms.affine_saturation F).1.pair
      (some ↑(a i)) (some ↑(a j)) (fun e => hij (a.injective (Units.ext (Option.some.inj e)))) u v
    by_contra no
    have miss (p : F × F) : ¬(p.1 * (a i : F) + p.2 = u ∧ p.1 * (a j : F) + p.2 = v) :=
      fun e => no ⟨p, Prod.ext e.1 e.2⟩
    simp [miss] at h

private theorem macNeish_pi {ι : Type} {X : ι → Type}
    {k n : ℕ} (e : Fin n ≃ ∀ i, X i)
    (h : ∀ i, ∃ L : Fin k → X i → X i → X i, IsMOLS L) :
    ∃ L : Fin k → Fin n → Fin n → Fin n, IsMOLS L := by
  choose L hL using h
  let A (j : Fin k) (x y : Fin n) := e.symm fun i => L i j (e x i) (e y i)
  have coord j x y i : e (A j x y) i = L i j (e x i) (e y i) := by simp [A]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro j x
    apply Finite.injective_iff_bijective.mp
    intro y y' eq
    apply e.injective
    funext i
    exact (hL i |>.row j (e x i)).1 (by rw [← coord, ← coord, eq])
  · intro j y
    apply Finite.injective_iff_bijective.mp
    intro x x' eq
    apply e.injective
    funext i
    apply (hL i |>.col j (e y i)).1
    change A j x y = A j x' y at eq
    simp only [← coord, eq]
  · intro j l hjl
    apply Finite.injective_iff_bijective.mp
    rintro ⟨x, y⟩ ⟨x', y'⟩ eq
    obtain ⟨hx, hy⟩ : A j x y = A j x' y' ∧ A l x y = A l x' y' := Prod.mk.inj eq
    have hcoord (i) : (e x i, e y i) = (e x' i, e y' i) := by
      apply ((hL i).orthogonal hjl).1
      simp only [← coord, hx, hy]
    exact Prod.ext (e.injective (funext fun i => (Prod.mk.inj (hcoord i)).1))
      (e.injective (funext fun i => (Prod.mk.inj (hcoord i)).2))

/-- **MacNeish's product bound.** Let $n ≥ 2$ be an integer. For each prime divisor $p$ of
$n$, write $e_p$ for its exponent in $n$. Put $m = \min_{p \mid n} p^{e_p}$, taking the
minimum over prime divisors only. There exist $m-1$ mutually orthogonal Latin squares of
order $n$, with rows, columns and symbols numbered from $0$ to $n-1$.

Source: [H. F. MacNeish, *Euler Squares*, Annals of Mathematics 23 (1922),
221–227][MacNeish1922Euler]. -/
public theorem macNeish {n : ℕ} (hn : 2 ≤ n) :
    let m := n.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hn) (fun p => p ^ n.factorization p)
    ∃ L : Fin (m - 1) → Fin n → Fin n → Fin n, IsMOLS L := by
  classical
  intro m
  let (p : n.primeFactors) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let X (p : n.primeFactors) := GaloisField p.val (n.factorization p.val)
  let (p : n.primeFactors) : Fintype (X p) := Fintype.ofFinite _
  have size (p : n.primeFactors) : Fintype.card (X p) = p.val ^ n.factorization p.val := by
    obtain ⟨hp, hd, hne⟩ := Nat.mem_primeFactors.mp p.property
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ (hp.factorization_pos_of_dvd hne hd).ne'
  have hcard : Fintype.card (∀ p, X p) = n := by
    rw [Fintype.card_pi]
    simp_rw [size]
    exact (Nat.prod_primeFactors_coe_pow_factorization (by omega)).symm
  apply macNeish_pi (Fintype.equivFinOfCardEq hcard).symm
  intro p
  apply macNeish_factor
  rw [size]
  exact Nat.sub_le_sub_right (Finset.inf'_le (fun q => q ^ n.factorization q) p.property) 1

end IsMOLS
