/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Filter Set
open scoped Topology

/-- **Concatenating lossy block codes gives a limit for their optimal fixed-budget rate.**
Let a memoryless source have a probability law on a finite nonempty alphabet. The reconstruction
alphabet can be arbitrary, and single-symbol distortion is nonnegative. For a real budget $D$,
assume
there is a feasible reconstruction at every length. A reconstruction of an $n$-symbol word is
feasible if its expected sum of coordinate distortions is at most $nD$. Let $M_n$ be the least
number of distinct output words among feasible deterministic reconstructions. Feasibility
forces $D\ge0$ and $M_n>0$. Then
$M_{a+b}\le M_aM_b$ and $(\log M_n)/n$ converges to its infimum over $n\ge1$. Rates use nats.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.2, (V.1), p. 545, asks for subadditivity of the log
code size and its limiting per-symbol infimum under separable distortion. The finite-source
form with an arbitrary reconstruction alphabet, image sizes, explicit feasibility and the
zero-length case is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem lossy_code_concatenation {X Y : Type*} [Fintype X] [Nonempty X]
    [DecidableEq Y] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1)
    (d : X → Y → ℝ) (hd : ∀ x y, 0 ≤ d x y) (D : ℝ) :
    let P := fun n (x : Fin n → X) => ∏ i,p (x i)
    let loss := fun n (x : Fin n → X) (y : Fin n → Y) => ∑ i,d (x i) (y i)
    let K := fun n => {k : ℕ | ∃ T : (Fin n → X) → (Fin n → Y),
      (Finset.univ.image T).card = k ∧ (∑ x,P n x * loss n x (T x)) ≤ n*D}
    let M := fun n => sInf (K n)
    (∀ n, (K n).Nonempty) → 0 ≤ D ∧ (∀ n, 0 < M n) ∧ (∀ a b, M (a+b) ≤ M a * M b) ∧
      Tendsto (fun n : ℕ => log (M n) / n) atTop
        (𝓝 (sInf ((fun n : ℕ => log (M n) / n) '' Ici 1))) := by
  classical
  intro P loss K M feasible
  have att n : M n ∈ K n := Nat.sInf_mem (feasible n)
  have pos n : 0<M n := by
    obtain ⟨T,e,_⟩ := att n; rw [← e]; exact card_pos.mpr (univ_nonempty.image T)
  have mass n : (∑ x,P n x)=1 := by
    dsimp only [P]; rw [← Fintype.prod_sum (fun (_ : Fin n) x => p x)]; simp [pn]
  have sub a b : M (a+b)≤M a*M b := by
    obtain ⟨U,cu,eu⟩ := att a; obtain ⟨V,cv,ev⟩ := att b
    let e := Fin.appendEquiv (α := X) a b
    let f := Fin.appendEquiv (α := Y) a b
    let T := fun x => f (U (e.symm x).1,V (e.symm x).2)
    have im : Finset.univ.image T ⊆ ((Finset.univ.image U) ×ˢ (Finset.univ.image V)).image f := by
      intro z hz; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨_,Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (mem_univ _),
        Finset.mem_image_of_mem _ (mem_univ _)⟩,rfl⟩
    have co := (Finset.card_le_card im).trans card_image_le
    rw [card_product,cu,cv] at co
    have mass' x y : P (a+b) (e (x,y))=P a x*P b y := by
      dsimp only [e,P,Fin.appendEquiv_apply]; rw [Fin.prod_univ_add]; simp
    have dl x y : loss (a+b) (e (x,y)) (T (e (x,y)))=loss a x (U x)+loss b y (V y) := by
      dsimp only [T]; rw [e.symm_apply_apply]; dsimp only [f,e,loss,Fin.appendEquiv_apply]
      rw [Fin.sum_univ_add]; simp
    have ex : (∑ x,P (a+b) x*loss (a+b) x (T x))=
        (∑ x,P a x*loss a x (U x)) + ∑ y,P b y*loss b y (V y) := by
      rw [← e.sum_comp,Fintype.sum_prod_type]; simp_rw [mass',dl,mul_add,sum_add_distrib]
      congr 1
      · simp_rw [mul_right_comm (P a _) (P b _) _,← mul_sum,mass,mul_one]
      · simp_rw [mul_assoc,← mul_sum,← sum_mul,mass,one_mul]
    have good : (Finset.univ.image T).card ∈ K (a+b) := ⟨T,rfl,by rw [ex,Nat.cast_add]; linarith⟩
    exact (Nat.sInf_le good).trans co
  have sublog : Subadditive (fun n => log (M n)) := by
    intro a b; have le : (M (a+b):ℝ)≤(M a:ℝ)*M b := by exact_mod_cast sub a b
    have h := log_le_log (Nat.cast_pos.mpr (pos _)) le
    rwa [log_mul (Nat.cast_ne_zero.mpr (pos _).ne') (Nat.cast_ne_zero.mpr (pos _).ne')] at h
  have budget : 0 ≤ D := by
    obtain ⟨T,_,h⟩ := att 1
    have nn : 0 ≤ ∑ x,P 1 x * loss 1 x (T x) := sum_nonneg fun x _ => mul_nonneg
      (prod_nonneg (f := fun i => p (x i)) (fun i _ => hp _))
      (sum_nonneg (f := fun i => d (x i) (T x i)) (fun i _ => hd _ _))
    simpa using nn.trans h
  refine ⟨budget,pos,sub,?_⟩
  have eq : sublog.lim=sInf ((fun n : ℕ => log (M n)/n) '' Ici 1) := by rw [Subadditive.lim]
  rw [← eq]; apply sublog.tendsto_lim
  refine ⟨0,?_⟩;rintro _ ⟨n,rfl⟩
  exact div_nonneg (log_nonneg (by exact_mod_cast pos n)) (Nat.cast_nonneg n)

end InformationTheory
