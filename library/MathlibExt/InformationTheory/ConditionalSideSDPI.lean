/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real
universe u

/-- **Retaining side information changes the strong data-processing recursion.**
On finite nonempty alphabets draw $B$, then $U$ given $B$, then $A$ given both. Generate
$W$ from $A$ through a channel chosen by $B$, independently of $U$ conditional on $(A,B)$.
Assume these probability tables are strictly positive. If every branch contracts relative
entropy between positive input laws by a common factor $c$, then
$I(U;B,W)\le(1-c)I(U;B)+c I(U;B,A)$. Logs are natural. The statement applies also when
one of the displayed informations vanishes; there is no division by information.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.3, (33.7) and its conditional-channel proof, p. 634. The display gives
the conditional mutual-information contraction inequality for the channel in that section. The
version in nats with finite positive rows, an observed side variable and bounded branch-specific
contraction factors is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_side_sdpi {B U X Y : Type u} [Fintype B] [Nonempty B] [Fintype U]
    [Nonempty U] [Fintype X] [Nonempty X] [Fintype Y] (w : B → ℝ) (h : B → U → ℝ)
    (p : B → U → X → ℝ) (K : B → X → Y → ℝ) (c : ℝ) :
    let law := fun {T : Type u} [Fintype T] (f : T → ℝ) => (∀ i, 0 < f i) ∧ (∑ i, f i) = 1
    let D := fun {T : Type u} [Fintype T] (f g : T → ℝ) => ∑ i, f i * log (f i / g i)
    let act := fun b (f : X → ℝ) y => ∑ x, f x * K b x y
    let m := fun i => ∑ b, w b * h b i
    let base := ∑ b, w b * D (h b) m
    let I := fun {T : Type u} [Fintype T] (f : B → U → T → ℝ) => ∑ b, w b * ∑ i, h b i*
      ∑ j, f b i j * log ((h b i * f b i j) / (m i * ∑ k, h b k * f b k j))
    law w → (∀ b, law (h b)) → (∀ b i, law (p b i)) → (∀ b x, law (K b x)) →
      (∀ b f g, law f → law g → D (act b f) (act b g) ≤ c * D f g) →
      I (fun b i => act b (p b i)) ≤ (1 - c) * base + c * I p := by
  intro law D act m base I wl hl pl kl factor
  let avg := fun {T : Type u} [Fintype T] (f : B → U → T → ℝ) b j => ∑ k,h b k*f b k j
  have avlaw {T : Type u} [Fintype T] f (fl : ∀ b i, law (f b i : T → ℝ)) b : law (avg f b) := by
    refine ⟨fun j => sum_pos (fun i _ => mul_pos ((hl b).1 i) ((fl b i).1 j)) univ_nonempty,?_⟩
    dsimp only [avg]; rw [sum_comm]; simp_rw [← mul_sum,(fl _ _).2,mul_one,(hl b).2]
  have actlaw b f (fl : law f) : law (act b f) := by
    refine ⟨fun y => sum_pos (fun x _ => mul_pos (fl.1 _) ((kl b x).1 y)) univ_nonempty,?_⟩
    dsimp only [act]; rw [sum_comm]; simp_rw [← mul_sum,(kl _ _).2,mul_one,fl.2]
  have mp i : 0<m i := sum_pos (fun b _ => mul_pos (wl.1 b) ((hl b).1 i)) univ_nonempty
  have splitI {T : Type u} [Fintype T] f (fl : ∀ b i, law (f b i : T → ℝ)) :
      I f=base+∑ b,w b*∑ i,h b i*D (f b i) (avg f b) := by
    have row b i : (∑ j, f b i j*log ((h b i*f b i j)/(m i*avg f b j))) =
        log (h b i/m i)+D (f b i) (avg f b) := by
      have eq j : f b i j*log ((h b i*f b i j)/(m i*avg f b j)) =
          f b i j*log (h b i/m i)+f b i j*log (f b i j/avg f b j) := by
        rw [mul_div_mul_comm,log_mul (div_pos ((hl b).1 i) (mp i)).ne'
          (div_pos ((fl b i).1 j) ((avlaw f fl b).1 j)).ne',mul_add]
      simp_rw [eq,sum_add_distrib,← sum_mul,(fl b i).2,one_mul]; rfl
    dsimp only [I]; change (∑ b,w b*∑ i,h b i*∑ j,f b i j*log ((h b i*f b i j)/(m i*avg f b j)))=_
    simp_rw [row,mul_add,sum_add_distrib,mul_add,sum_add_distrib]; rfl
  let out := fun b i => act b (p b i)
  have exch b : avg out b=act b (avg p b) := by
    funext y
    dsimp only [avg,out,act]
    simp_rw [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro i _
    ring
  rw [splitI _ (fun b i => actlaw _ _ (pl b i)),splitI p pl]
  have le := sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
      (factor b _ _ (pl b i) (avlaw p pl b)) ((hl b).1 i).le)) (wl.1 b).le
  have e : (∑ b,w b*∑ i,h b i*(c*D (p b i) (avg p b)))=c*∑ b,w b*∑ i,h b i*D (p b i) (avg p b) := by
    simp_rw [mul_left_comm (h _ _) c,← mul_sum,mul_left_comm (w _) c,← mul_sum]
  change base+(∑ b,w b*∑ i,h b i*D (out b i) (avg out b))≤_
  simp_rw [exch]; rw [e] at le; dsimp only [out]; linarith

end InformationTheory
