/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace InformationTheory

private theorem tail_certificate {I : Type*} [Fintype I]
    (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (i j : I) (ne : i ≠ j)
    (m : ℝ) (h : ∀ k, m ≤ p k / q k) :
    0<1-q i ∧ 0<1-p i ∧ m ≤ (1-p i)/(1-q i) ∧
      ((1-p i)/(1-q i)=m ↔ ∀ k, k≠i → p k/q k=m) := by
  classical
  let E := univ.erase i
  have mem (k : I) : k∈E ↔ k≠i := by simp [E]
  have en : E.Nonempty := ⟨j,(mem j).mpr ne.symm⟩
  have sum (t : I → ℝ) (st : ∑ k,t k=1) : ∑ k∈E,t k=1-t i := by
    have a := sum_erase_add (s:=univ) t (mem_univ i); change (∑ k∈E,t k)+t i=_ at a; linarith
  have qi : 0<1-q i := sum q sq ▸ sum_pos (fun k _ => pq k) en
  have pi : 0<1-p i := sum p sp ▸ sum_pos (fun k _ => pp k) en
  have nn (k : I) : 0≤p k-m*q k := sub_nonneg.mpr ((le_div_iff₀ (pq k)).mp (h k))
  have val : ∑ k∈E,(p k-m*q k)=1-p i-m*(1-q i) := by
    rw [sum_sub_distrib,← mul_sum,sum p sp,sum q sq]
  have pos := sum_nonneg (s:=E) fun k _ => nn k
  rw [val] at pos
  refine ⟨qi,pi,(le_div_iff₀ qi).mpr (by linarith),?_⟩
  rw [div_eq_iff qi.ne']; constructor
  · intro e k hk
    have zero : ∑ k∈E,(p k-m*q k)=0 := by rw [val]; linarith
    have z := ((sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).1 zero) k ((mem k).2 hk)
    exact (div_eq_iff (pq k).ne').2 (sub_eq_zero.mp z)
  · intro e; have zero : ∑ k∈E,(p k-m*q k)=0 := sum_eq_zero fun k hk =>
                  sub_eq_zero.mpr ((div_eq_iff (pq k).ne').mp (e k ((mem k).1 hk)))
    linarith only [zero,val]

/-- **A lone dissenter expands extreme odds, strictly beyond a binary alphabet.**
Let $p,q$ be strictly positive laws on the same finite alphabet, and let $i,j$ attain distinct
largest and smallest ratios $p_k/q_k$. For positive constants $a,b$ and $n\ge0$ put
$c_g(t)_k=g\,(n+3)\,t_k^{n+2}(1-t_k)$. The odds ratio
$\bigl(c_a(p)_i/c_b(q)_i\bigr)/\bigl(c_a(p)_j/c_b(q)_j\bigr)$ is at least
$\bigl((p_i/q_i)/(p_j/q_j)\bigr)^{n+1}$, with equality exactly when $i,j$ exhaust the
alphabet. The constants $a,b$ cancel.

Reading, not proved here: $c_g(t)_k$ is read as $g$ times the probability, for an independent
panel of $n+3$ labels drawn from $t$, that one draw differs from all the others, the others
agree, and the repeated label is $k$; $a,b$ are read as unknown retention factors.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.19, p. 178, for batches of independent observations from two laws.
Proved here: the sharp odds expansion and its exact alphabet-size exception after selection.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem lone_dissenter_odds_expansion {I : Type*} [Fintype I]
    (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (i j : I)
    (hi : ∀ k, p k / q k ≤ p i / q i) (hj : ∀ k, p j / q j ≤ p k / q k)
    (sep : p j / q j < p i / q i) (a b : ℝ) (pa : 0 < a) (pb : 0 < b) (n : ℕ) :
    let cell := fun (g : ℝ) (t : I → ℝ) k => g*(n+3)*t k^(n+2)*(1-t k)
    let odds := (cell a p i/cell b q i)/(cell a p j/cell b q j)
    let r := (p i/q i)/(p j/q j)
    r^(n+1)≤odds ∧ (odds=r^(n+1) ↔ ∀ k, k=i ∨ k=j) := by
  let u := p i/q i; let l := p j/q j
  have pu : 0<u := div_pos (pp i) (pq i); have pl : 0<l := div_pos (pp j) (pq j)
  have ne : i≠j := fun h => by subst j; exact lt_irrefl _ sep
  obtain ⟨qi,pi,left,leq⟩ := tail_certificate p q pp pq sp sq i j ne l hj
  have rev (k : I) : q i/p i ≤ q k/p k := by
    apply (div_le_div_iff₀ (pp i) (pp k)).2; have h := (div_le_div_iff₀ (pq k) (pq i)).mp (hi k)
    linarith
  obtain ⟨pj,qj,right,req⟩ := tail_certificate q p pq pp sq sp j i ne.symm (q i/p i) rev
  let U := (1-p i)/(1-q i); let L := (1-p j)/(1-q j)
  have pU : 0<U := div_pos pi qi; have pL : 0<L := div_pos pj qj
  have lu : L≤u := by
    apply (div_le_div_iff₀ qj (pq i)).mpr
    have e := (div_le_div_iff₀ (pp i) pj).mp right; linarith
  have uL : L=u ↔ ∀ k, k≠j → p k/q k=u := by
    have inv1 : (1-q j)/(1-p j)=L⁻¹ := by simp [L]
    have inv2 (k : I) : q k/p k=(p k/q k)⁻¹ := by simp
    rw [inv1,inv2 i] at req
    constructor
    · intro h k nk; apply inv_injective
      rw [← inv2 k]; exact req.mp (congrArg Inv.inv h) k nk
    · intro h; apply inv_injective; apply req.mpr; intro k nk
      rw [inv2 k]; exact congrArg Inv.inv (h k nk)
  have bounds : l*L ≤ u*U := (mul_le_mul_of_nonneg_left lu pl.le).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left left pu.le)
  have equal : u*U=l*L ↔ ∀ k, k=i ∨ k=j := by
    constructor
    · intro e
      have uu : U=l := by
        by_contra h
        have h' : l<U := lt_of_le_of_ne left (Ne.symm h)
        nlinarith only [e,mul_pos pu (sub_pos.mpr h'),mul_nonneg pl.le (sub_nonneg.mpr lu)]
      have ll : L=u := by
        rw [uu,mul_comm u l] at e
        exact (mul_left_cancel₀ pl.ne' e).symm
      intro k; by_cases ki : k=i
      · exact Or.inl ki
      · right; by_contra kj; have e1 := (leq.mp uu) k ki; have e2 := (uL.mp ll) k kj
        exact sep.ne (e1.symm.trans e2)
    · intro all
      have e1 := leq.mpr fun k hk => by rw [(all k).resolve_left hk]
      have e2 := uL.mpr fun k hk => by rw [(all k).resolve_right hk]
      change U=l at e1; rw [e1,e2]; ring
  let r := u/l
  have pr : 0<r := div_pos pu pl
  have raw (k : I) (hk : 0<1-q k) :
      (a*(n+3)*p k^(n+2)*(1-p k))/(b*(n+3)*q k^(n+2)*(1-q k)) =
      (a/b)*(p k/q k)^(n+2)*((1-p k)/(1-q k)) := by
    rw [div_pow]; field_simp [hk.ne',(pq k).ne']
  dsimp only
  rw [raw i qi,raw j qj]
  change r^(n+1)≤(a/b*u^(n+2)*U)/(a/b*l^(n+2)*L) ∧ _
  have frac : (a/b*u^(n+2)*U)/(a/b*l^(n+2)*L)=r^(n+1)*(u*U)/(l*L) := by
    change _ = (u/l)^(n+1)*(u*U)/(l*L)
    rw [show (u/l)^(n+1)=u^(n+1)/l^(n+1) by rw [div_pow],
      show u^(n+2)=u^(n+1)*u by rw [pow_succ],show l^(n+2)=l^(n+1)*l by rw [pow_succ]]
    field_simp [pa.ne',pb.ne',pl.ne',pL.ne']
  rw [frac]; change _ ∧ (_=r^(n+1) ↔ _)
  have lg := mul_pos pl pL; have pg := pow_pos pr (n+1)
  rw [le_div_iff₀ lg,div_eq_iff lg.ne',mul_right_inj' pg.ne']
  exact ⟨mul_le_mul_of_nonneg_left bounds pg.le,equal⟩

end InformationTheory
