/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod

namespace InformationTheory

open Real Finset

/-- **Directed information is the KL cost of removing forward dependence over two uses.**
On finite nonempty alphabets, draw the first input $x$ from $p$, observe $y$ from $A_x$, draw
$u$ from the feedback encoder $B_{xy}$, then observe $v$ from $C_{xyu}$. Assume all these
laws are strictly positive. Keep the input policy but replace the channel by any strictly
positive output-only law $R(y,v)$. The least KL divergence from the original experiment to
these references equals $I(X;Y)+I(X,U;V\mid Y)$ in nats. The excess cost of using $R$ is
exactly the divergence from the true output-pair law to $R$, so the true output law attains
the minimum. An output-only law can generate $y$ first and then $v$ conditional on $y$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §23.2, Definition 23.5 and Lemma 23.6, pp. 449–450, give the
directed-information minimum; §4.1, (4.2), p. 67, gives the one-step KL decomposition. For two
uses with fixed input policy, this formalization proves the exact output-pair KL remainder for
every positive reference law.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_use_directed_projection {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (p : X → ℝ) (A : X → Y → ℝ) (B : X → Y → X → ℝ) (C : X → Y → X → Y → ℝ)
    (hp : ∀ x, 0 < p x) (hA : ∀ x y, 0 < A x y) (hB : ∀ x y u, 0 < B x y u)
    (hC : ∀ x y u v, 0 < C x y u v) (pn : ∑ x, p x = 1) (an : ∀ x, ∑ y, A x y = 1)
    (bn : ∀ x y, ∑ u, B x y u = 1) (cn : ∀ x y u, ∑ v, C x y u v = 1) :
    let P := fun (i : X × X) (j : Y × Y) => p i.1*A i.1 j.1*B i.1 j.1 i.2*C i.1 j.1 i.2 j.2
    let out := fun j => ∑ i, P i j
    let first := fun y => ∑ x, p x*A x y
    let info := ∑ i, ∑ j, P i j*(log (A i.1 j.1/first j.1)+
      log (C i.1 j.1 i.2 j.2/(out j/first j.1)))
    let KL := fun R : Y × Y → ℝ => ∑ i, ∑ j, P i j*log (P i j/(p i.1*B i.1 j.1 i.2*R j))
    let law := fun R : Y × Y → ℝ => (∀ j, 0<R j) ∧ ∑ j, R j=1
    (∀ R, law R → KL R = info+∑ j, out j*log (out j/R j)) ∧
      IsLeast {d : ℝ | ∃ R, law R ∧ d=KL R} info := by
  classical
  intro P out first info KL law
  have pos i j : 0 < P i j := mul_pos (mul_pos (mul_pos (hp _) (hA _ _)) (hB _ _ _)) (hC _ _ _ _)
  have o0 j : 0<out j := sum_pos (fun i _ => pos i j) univ_nonempty
  have f0 y : 0<first y := sum_pos (fun x _ => mul_pos (hp _) (hA _ _)) univ_nonempty
  have on : ∑ j, out j=1 := by
    dsimp only [out]; rw [sum_comm]; dsimp only [P]
    simp only [Fintype.sum_prod_type,← mul_sum,cn,mul_one]
    apply Eq.trans _ pn; apply sum_congr rfl; intro x _; rw [sum_comm]
    simp only [← mul_sum,bn,mul_one,an]
  have split (R : Y × Y → ℝ) (lr : law R) : KL R = info+∑ j, out j*log (out j/R j) := by
    have e i j : log (P i j/(p i.1*B i.1 j.1 i.2*R j)) =
        log (A i.1 j.1/first j.1)+
      log (C i.1 j.1 i.2 j.2/(out j/first j.1))+log (out j/R j) := by
      rw [← log_mul (div_pos (hA _ _) (f0 _)).ne'
          (div_pos (hC _ _ _ _) (div_pos (o0 _) (f0 _))).ne',
        ← log_mul (mul_pos (div_pos (hA _ _) (f0 _))
          (div_pos (hC _ _ _ _) (div_pos (o0 _) (f0 _)))).ne'
          (div_pos (o0 _) (lr.1 _)).ne']
      congr 1; dsimp only [P]
      field_simp [(hp _).ne',(hB _ _ _).ne',(f0 _).ne',(o0 _).ne',(lr.1 _).ne']
    dsimp only [KL,info]; simp_rw [e,mul_add,sum_add_distrib]; congr 1
    rw [sum_comm]; simp_rw [← sum_mul]; rfl
  refine ⟨split,⟨⟨out,⟨o0,on⟩,?_⟩,?_⟩⟩
  · rw [split out ⟨o0,on⟩]; simp [(o0 _).ne']
  · rintro _ ⟨R,lr,rfl⟩; rw [split R lr]; apply le_add_of_nonneg_right
    have id j : R j*klFun (out j/R j) = out j*log (out j/R j)-out j+R j := by
      dsimp [klFun]; field_simp [(lr.1 j).ne']; ring
    have hh := sum_nonneg (s := univ) fun j _ =>
      mul_nonneg (lr.1 j).le (klFun_nonneg (div_pos (o0 j) (lr.1 j)).le)
    simp_rw [id,sum_add_distrib,sum_sub_distrib,on,lr.2] at hh; linarith

end InformationTheory
