/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.RestrictedParents
public import MathlibExt.Combinatorics.UniversalCycles.SliceIncidence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact fractional paired bulk confined to a specified macroscopic slice
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem sizes (c v L p : ℕ) (hc : 0 < c) (hp : 0 < p) :
    ∃ d N : ℕ, 0 < d ∧ 0 < N ∧ ∀ n ≥ N, ∃ M : ℕ, 0 < M ∧ n ≤ 4 * c * M ∧
      (∀ a : ℕ, n ≤ c * a → M + v ≤ a) ∧ (L + 1) * p * (n / d) ≤ M := by
  let q := 2 * c
  let k := (L + 1) * p
  have qp : 0 < q := Nat.mul_pos (by decide) hc
  have kp : 0 < k := Nat.mul_pos (Nat.succ_pos _) hp
  refine ⟨q * k,q * (v + 1),Nat.mul_pos qp kp,Nat.mul_pos qp (Nat.succ_pos _),?_⟩
  intro n large
  let M := n / q
  have big : v + 1 ≤ M := (Nat.le_div_iff_mul_le qp).mpr (Nat.mul_comm .. ▸ large)
  have pos : 0 < M := by omega
  have upper : n < (M + 1) * q := (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self M)
  have low := Nat.div_mul_le_self n q
  refine ⟨M,pos,upper.le.trans ((Nat.mul_le_mul_right q (show M + 1 ≤ 2 * M by omega)).trans_eq
    (by dsimp only [q]; ring)),?_,?_⟩
  · intro a ha; apply Nat.le_of_mul_le_mul_left _ hc
    have two : c * (2 * M) = M * q := by dsimp only [q]; ring
    exact (Nat.mul_le_mul_left c (show M + v ≤ 2 * M by omega)).trans (two ▸ low.trans ha)
  · rw [← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le M k

private theorem precision {L p b M D count : ℕ} (mp : 0 < M) (up : count ≤ D)
    (cap : (L + 1) * p * b ≤ M) (loss : M * (D - count) ≤ p * b * D) : L * (D - count) ≤ count := by
  have cancel : M * ((L + 1) * (D - count)) ≤ M * D := calc
    _ = (L + 1) * (M * (D - count)) := by ring
    _ ≤ (L + 1) * (p * b * D) := Nat.mul_le_mul_left _ loss
    _ = ((L + 1) * p * b) * D := by ring
    _ ≤ M * D := Nat.mul_le_mul_right _ cap
  have final := Nat.le_of_mul_le_mul_left cancel mp
  rw [Nat.succ_mul] at final; omega

/-- **Spread transversal grids of prescribed width on a single slice.** For rank
$r>0$, width $a>0$ and side factor $c>0$, choose $d,N,C>0$ uniformly in the profile.
Let each side have at least $n/c$ letters, with $n\ge N$. If through each $(r-1)$-set
at most $n/d$ eligible rank-$r$ edges of the chosen side-count are absent, then the
present edges have an exact positive rational cover by transversal grids of width
$a$ inside that slice. Distinct edges have joint load at most $C/n$. Each tile comes
with an actual grid embedding, rather than a partition assumption about the host.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: fractional decomposition; explicit slice-supported grids)][glockKuhnLoOsthus2023]. -/
public theorem fractional_grid_slice (r a c : ℕ) (hr : 0 < r) (ha : 0 < a) (hc : 0 < c) :
    ∃ d N C : ℕ, 0 < d ∧ 0 < N ∧ 0 < C ∧ ∀ n ≥ N, ∀ (A : Finset (Fin n)) (t : ℕ), t ≤ r →
      n ≤ c * A.card → n ≤ c * (Finset.univ \ A).card → ∀ H ⊆ sliceEdges A r t,
      (∀ s : Finset (Fin n), s.card = r - 1 →
        ((sliceEdges A r t \ H).filter (s ⊆ ·)).card ≤ n / d) →
      ∃ (I : Type) (_ : Fintype I) (P : I → Finset (Finset (Fin n))) (w : I → ℚ),
        (∀ i, (P i).card = a ^ r ∧ 0 < w i ∧ P i ⊆ H ∧
          ∃ g : Fin r × Fin a ↪ Fin n, P i = Finset.univ.image (gridPoint g)) ∧
        (∀ e ∈ H, (∑ i, if e ∈ P i then w i else 0) = 1) ∧ ∀ e ∈ H, ∀ f ∈ H, e ≠ f →
          (∑ i, if e ∈ P i ∧ f ∈ P i then w i else 0) ≤ (C : ℚ) / n := by
  classical
  let V := Fin r × Fin (a + 1)
  let row := gridPoint (Function.Embedding.refl V)
  let F := Finset.univ.image row
  let p := (a + 1) ^ r
  let v := r * (a + 1)
  let L := 2 * p * a ^ r
  have pp : 0 < p := Nat.pow_pos (by omega)
  have vp : 0 < v := Nat.mul_pos hr (by omega)
  have vs : Fintype.card V = v := by simp [V,v]
  have ps : F.card = p := by
    dsimp only [F,row]; rw [Finset.card_image_of_injective _ (gridPoint_injective _)]; simp [p]
  obtain ⟨d,N,dp,np,go⟩ := sizes c v L p hc pp
  let C := 2 * p * v * (4 * c)
  have cp : 0 < C := by dsimp only [C]; positivity
  refine ⟨d,N,C,dp,np,cp,?_⟩
  intro n big A t tr aa ac H sub miss
  obtain ⟨M,mp,scale,space,cap⟩ := go n big
  obtain ⟨T,_,ts⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin r)))
    (by simpa using tr)
  let B := Finset.univ.filter fun z : V ↦ z.1 ∈ T
  have shape (s) (hs : s ∈ F) : s.card = r ∧ (s ∩ B).card = t := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hs
    let f (i : Fin r) := (i,u i)
    have inj : Function.Injective f := fun i j eq ↦ congrArg Prod.fst eq
    have eq : row u ∩ B = T.image f := by
      ext z; change (z ∈ Finset.univ.image f ∩ B) ↔ _
      constructor
      · intro h; obtain ⟨hit,zB⟩ := Finset.mem_inter.mp h
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hit
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mp zB).2
      · intro h; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    rw [eq,Finset.card_image_of_injective _ inj,ts]; constructor
    · change (Finset.univ.image f).card = r; rw [Finset.card_image_of_injective _ inj]; simp
    · rfl
  let G := (alignedPlacements B A).filter fun g : V ↪ Fin n ↦ ∀ s ∈ F, s.image g ∈ H
  have eq (g : V ↪ Fin n) (u) : (row u).image g = gridPoint g u := by
    dsimp only [row,gridPoint]; rw [Finset.image_image]; rfl
  have chart (g : V ↪ Fin n) : F.image (Finset.image g) = Finset.univ.image (gridPoint g) := by
    dsimp only [F]; rw [Finset.image_image]; exact Finset.image_congr fun u _ ↦ eq g u
  obtain ⟨D,Dp,reg⟩ := slice_parent_counts B A F H r t M (n / d) (Finset.card_pos.mp (ps ▸ pp))
    ⟨vs ▸ space _ aa,vs ▸ space _ ac⟩ shape sub miss
  have regular (e) (he : e ∈ H) := reg e he
  simp only [chart,ps,vs] at regular
  obtain ⟨I,fi,P,w,good,full,pair⟩ := restricted_grid_cover r a ha H (fun e he ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (sub he)).1).2) G (fun g hg u ↦ eq g u ▸
      (Finset.mem_filter.mp hg).2 _ (Finset.mem_image_of_mem row (Finset.mem_univ u)))
    D M v Dp mp (fun e he ↦ ⟨(regular e he).1, precision mp (regular e he).1 cap (regular e he).2.1,
      (regular e he).2.2⟩)
  refine ⟨I,fi,P,w,good,full,fun e he f hf ne ↦ (pair e he f hf ne).trans ?_⟩
  have npos : 0 < (n:ℚ) := by exact_mod_cast np.trans_le big
  apply (div_le_div_iff₀ (by exact_mod_cast mp) npos).mpr
  change _ ≤ (C : ℚ) * M
  have calcN : (2 * p * v) * n ≤ C * M :=
    (Nat.mul_le_mul_left (2 * p * v) scale).trans_eq (by dsimp [C]; ring)
  exact_mod_cast calcN

/-- **Slice-supported spread fractional paired packing.** Fix $r>0$ and a positive side
factor $c$. There are $d,N,C>0$ before the choice of slice or host. Split $n\ge N$ letters
into two sides each of size at least $n/c$. In any profile $0\le t\le r$, suppose each
$(r-1)$-root has at most $\lfloor n/d\rfloor$ missing *eligible* extensions. There is an
exact rational fractional cover of the live slice by paired tiles of $(r+1)^r$ edges,
all of that very profile, with positive weights and pair load at most $C/n$. Ineligible
profiles, including the entire protected child when $t>0$, are never counted as holes.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: paired transversal grids;
two - color slice cover)][glockJoosKuhnOsthus2020]. -/
public theorem fractional_paired_slice (r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    ∃ d N C : ℕ, 0 < d ∧ 0 < N ∧ 0 < C ∧ ∀ n ≥ N, ∀ (A : Finset (Fin n)) (t : ℕ), t ≤ r →
      n ≤ c * A.card → n ≤ c * (Finset.univ \ A).card → ∀ H ⊆ sliceEdges A r t,
      (∀ s : Finset (Fin n), s.card = r - 1 →
        ((sliceEdges A r t \ H).filter (s ⊆ ·)).card ≤ n / d) →
      ∃ (I : Type) (_ : Fintype I) (P : I → Finset (Finset (Fin n))) (w : I → ℚ),
        (∀ i, (P i).card = (r + 1) ^ r ∧ 0 < w i ∧ P i ⊆ H ∧ HasPairedPathPartition r (P i)) ∧
        (∀ e ∈ H, (∑ i, if e ∈ P i then w i else 0) = 1) ∧ ∀ e ∈ H, ∀ f ∈ H, e ≠ f →
          (∑ i, if e ∈ P i ∧ f ∈ P i then w i else 0) ≤ (C : ℚ) / n := by
  classical
  obtain ⟨d,N,C,dp,np,cp,cover⟩ := fractional_grid_slice r (r+1) c hr (Nat.succ_pos _) hc
  refine ⟨d,N,C,dp,np,cp,?_⟩
  intro n big A t tr aa ac H sub miss
  obtain ⟨I,fi,P,w,tiles,full,spread⟩ := cover n big A t tr aa ac H sub miss
  refine ⟨I,fi,P,w,fun i ↦ ?_,full,spread⟩
  obtain ⟨size,wp,legal,g,eq⟩ := tiles i
  exact ⟨size,wp,legal,eq.symm ▸ paired_on_embedded_grid hr g⟩

end MathlibExt.Combinatorics.UniversalCycles
