/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Permutation extraction conditional on distinct support

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §6.1.1, “IID-Bit Sources”, p. 167, whose von Neumann pair rule is
the case of alphabet $\{0,1\}$ and $k=2$. Vadhan motivates exact extraction from biased draws. This
block rule outputs an ordering rather than a bit and allows public disclosure of the whole accepted
support. The general alphabet and block length are proved here; whether the work cited in the
chapter notes (p. 209) states them has not been checked.
-/

@[expose] public section
namespace MathlibExt.Probability.DistinctSymbolOrderExtraction
open Finset
variable {A : Type*} [DecidableEq A]

/-- **Fill the positions of a distinct block in a specified order.** Choose once and
for all an enumeration of each support with the required size. A permutation of the
positions reorders this enumeration. No knowledge of the input probabilities is used to
choose the order; the enumeration is `Finset.equivFinOfCardEq`.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §6.1.1, “IID-Bit Sources”, p. 167, whose von Neumann pair rule is
the case of alphabet $\{0,1\}$ and $k=2$. Vadhan motivates exact extraction from biased samples. The
permuted enumeration below uses arbitrary distinct alphabet symbols, not just binary inputs. -/
noncomputable def fill {k : ℕ} (S : Finset A) (h : S.card = k)
    (σ : Equiv.Perm (Fin k)) (i : Fin k) : A :=
  ((S.equivFinOfCardEq h).symm (σ i)).val

private theorem support_fill {k : ℕ} (S : Finset A) (h : S.card = k) (σ : Equiv.Perm (Fin k)) :
    univ.image (fill S h σ)=S := by
  ext a; simp only [mem_image,mem_univ,true_and]; constructor
  · rintro ⟨i,rfl⟩; exact ((S.equivFinOfCardEq h).symm (σ i)).property
  · intro m; exact ⟨σ.symm ((S.equivFinOfCardEq h) ⟨a,m⟩),by simp [fill]⟩

/-- **A distinct block encodes exactly a support and a permutation.** In a finite
alphabet, partition the accepted length-$k$ blocks by their set of distinct symbols.
Within a given size-$k$ support every accepted ordering is uniquely the fill for a
permutation. This includes the empty word and alphabets too small for the requested block length.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §6.1.1, “IID-Bit Sources”, p. 167, whose von Neumann pair rule is
the case of alphabet $\{0,1\}$ and $k=2$. The source treats extracting uniform outputs from
imperfect sources. This structural part isolates the ordering information still present when the set
is revealed. -/
theorem uniqueOrder {k : ℕ} (x : Fin k → A) (hx : Function.Injective x) :
    ∃ h : (univ.image x).card=k, ∃! σ : Equiv.Perm (Fin k),fill (univ.image x) h σ=x := by
  classical
  have size : (univ.image x).card=k := by
    rw [card_image_of_injective _ hx,card_univ,Fintype.card_fin]
  refine ⟨size,?_⟩
  let S := univ.image x; let f : Fin k → S := fun i ↦ ⟨x i,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective f := by
    refine ⟨fun i j h ↦ hx (congrArg Subtype.val h),?_⟩
    rintro ⟨a,ha⟩; obtain ⟨i,_,hit⟩ := mem_image.mp ha; exact ⟨i,Subtype.ext hit⟩
  let σ := (Equiv.ofBijective f bij).trans (S.equivFinOfCardEq size)
  have yes : fill S size σ=x := by funext i; simp [σ,fill,f,Equiv.ofBijective]
  refine ⟨σ,yes,?_⟩; intro τ h; ext i
  have eq := congrFun (h.trans yes.symm) i
  exact congrArg Fin.val ((S.equivFinOfCardEq size).symm.injective (Subtype.ext eq))

/-- **Every ordering gets the same raw mass over its slice.** For real weights $p$ and a family
$F$ of size-$k$ supports, the slice of an ordering $\sigma$ is the set of fills of the supports in
$F$ in the order $\sigma$. The sum of $\prod_i p(x_i)$ over the slice of $\sigma$ is
$\sum_{S\in F}\prod_{a\in S}p(a)$, the same for every $\sigma$, and the sum over all orderings is
$k!$ times that. Here $k$ is the number of positions.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §6.1.1, “IID-Bit Sources”, p. 167, whose von Neumann pair rule is
the case of alphabet $\{0,1\}$ and $k=2$. Vadhan discusses uniform outputs produced from independent
biased inputs. Here equal product weights within each support give an exact joint law with the
disclosed support. -/
theorem joint (p : A → ℝ) (k : ℕ) (F : Finset (Finset A)) (valid : ∀ S ∈ F, S.card = k) :
    let mass := fun x : Fin k → A ↦ ∏ i,p (x i)
    let slice := fun σ : Equiv.Perm (Fin k) ↦ F.attach.image
      (fun S ↦ fill S.val (valid _ S.property) σ)
    (∀ σ,(∑ x ∈ slice σ,mass x)=∑ S ∈ F,∏ a ∈ S,p a) ∧
      (∑ σ : Equiv.Perm (Fin k),∑ x ∈ slice σ,mass x)=(k.factorial:ℝ)*∑ S ∈ F,∏ a ∈ S,p a := by
  classical
  intro mass slice
  have eq (σ : Equiv.Perm (Fin k)) : (∑ x ∈ slice σ,mass x)=∑ S ∈ F,∏ a ∈ S,p a := by
    unfold slice; rw [sum_image]; swap
    · intro s _ t _ h; apply Subtype.ext; exact (support_fill _ _ σ).symm.trans
        ((congrArg (fun x : Fin k → A ↦ univ.image x) h).trans (support_fill _ _ σ))
    rw [← sum_attach F (fun S ↦ ∏ a ∈ S,p a)]; apply sum_congr rfl; intro S _
    let e := S.val.equivFinOfCardEq (valid _ S.property)
    change (∏ i,p (e.symm (σ i)).val)=_
    rw [Equiv.prod_comp σ (fun j ↦ p (e.symm j).val),Equiv.prod_comp e.symm (fun j ↦ p j.val)]
    exact prod_attach ..
  exact ⟨eq,by simp_rw [eq,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]⟩

end MathlibExt.Probability.DistinctSymbolOrderExtraction
