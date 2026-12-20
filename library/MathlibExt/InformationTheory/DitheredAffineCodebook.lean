/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Basic

namespace InformationTheory

open Matrix Finset
open scoped Matrix

/-- **Pairwise uniformity of dithered linear codewords.** Over a finite field of size $q$,
choose an $n$-by-$k$ generator matrix and an $n$-symbol offset uniformly and independently,
without conditioning on rank. Map each $k$-symbol message $u$ to $Gu+h$. For different
messages the ordered output pair is uniform on the $q^{2n}$ pairs. Moreover the full encoding
map determines both random choices, so the ensemble has exactly $q^{nk+n}$ distinct codebooks
when words are indexed by their message. No claim of joint independence of all words is made.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §18.6, proof of Theorem 18.13, steps 1–2 and ensemble-size discussion,
pp. 364–366. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dithered_affine_codebook (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) : let S := Matrix (Fin n) (Fin k) F × (Fin n → F)
    let enc := fun (s : S) (u : Fin k → F) => s.1 *ᵥ u + s.2
    Function.Injective enc ∧ Fintype.card S = (Fintype.card F)^(n*k+n) ∧
      ∀ u v, u ≠ v → ∀ a b, (univ.filter fun s : S => enc s u=a ∧ enc s v=b).card *
        (Fintype.card F)^(2*n) = Fintype.card S := by
  classical
  intro S enc
  constructor
  · rintro ⟨G,h⟩ ⟨H,d⟩ e
    have hd : h=d := by simpa [enc] using congrFun e 0
    subst d; congr 1; ext i j
    have He := congrFun e (Pi.single j 1)
    have m := congrFun
      (add_right_cancel (show G *ᵥ Pi.single j 1+h = H *ᵥ Pi.single j 1+h from He)) i
    simpa [mulVec,single_dotProduct,dotProduct_single] using m
  constructor
  · dsimp only [S]; rw [Fintype.card_prod]; change Fintype.card (Fin n → Fin k → F)*_ = _
    simp only [Fintype.card_fun,Fintype.card_fin,pow_add,pow_mul]
    rw [← pow_mul,← pow_mul,Nat.mul_comm n k]
  · intro u v ne a b
    let f : S →+ ((Fin n → F) × (Fin n → F)) := {
      toFun := fun s => (enc s u,enc s v)
      map_zero' := by simp [enc]
      map_add' := by rintro ⟨G,h⟩ ⟨H,d⟩; change ((G+H) *ᵥ u+(h+d),(G+H) *ᵥ v+(h+d)) = _
                     simp [enc,add_mulVec,add_comm,add_left_comm] }
    have idx : ∃ j, u j ≠ v j := by contrapose! ne; funext j; exact ne j
    obtain ⟨j,hj⟩ := idx
    have surj : Function.Surjective f := by
      rintro ⟨a,b⟩
      let G : Matrix (Fin n) (Fin k) F := Matrix.of fun i => Pi.single j ((b i-a i)/(v j-u j))
      refine ⟨(G,a-G *ᵥ u),?_⟩; apply Prod.ext
      · change G *ᵥ u+(a-G *ᵥ u) = a; abel
      · funext i; change G i ⬝ᵥ v + (a i-G i ⬝ᵥ u) = b i
        change Pi.single j ((b i-a i)/(v j-u j)) ⬝ᵥ v +
          (a i-Pi.single j ((b i-a i)/(v j-u j)) ⬝ᵥ u) = _
        rw [single_dotProduct,single_dotProduct]; field_simp [sub_ne_zero.mpr hj.symm]; ring
    let set := univ.filter fun s : S => enc s u=a ∧ enc s v=b
    have eq : ↥set ≃ f ⁻¹' {(a,b)} := Equiv.subtypeEquivRight fun s => by simp [set,f,Prod.ext_iff]
    have c := AddSubgroup.card_ker_mul_card_of_surjective surj
    have e := eq.trans (AddMonoidHom.fiberEquivKerOfSurjective surj (a,b))
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card (α := ↥set),Fintype.card_coe,
      Nat.card_eq_fintype_card,
      Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.card_eq_fintype_card] at c
    change set.card * _ = _; simpa [two_mul,pow_add] using c

end InformationTheory
