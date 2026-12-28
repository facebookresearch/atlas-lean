/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Iteration

/-!
# Tracking inherited holes separately from current packing load
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private abbrev loss {n : ℕ} (k : ℕ) (U : Finset (Fin n)) (G : Finset (Finset (Fin n)))
    (s : Finset (Fin n)) := ((U.powersetCard k \ G).filter (s ⊆ ·)).card

private theorem layer_sub {n k : ℕ} {W V : Finset (Fin n)} (h : W ⊆ V) :
    W.powersetCard k ⊆ V.powersetCard k := fun _ he ↦ Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp he).1.trans h, (Finset.mem_powersetCard.mp he).2⟩

private theorem protected_holes {n k : ℕ} {W V : Finset (Fin n)} (h : W ⊆ V)
    (G P : Finset (Finset (Fin n))) (keep : Disjoint P (W.powersetCard k)) :
    W.powersetCard k \ (G \ P) ⊆ V.powersetCard k \ G := by
  intro e he
  obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_sdiff.mpr ⟨layer_sub h hw, fun hg ↦ hn (Finset.mem_sdiff.mpr
    ⟨hg, fun hp ↦ Finset.disjoint_left.mp keep hp hw⟩)⟩

/- **Two-level accounting for inherited holes.** Let $W\subseteq V$ and remove a packing
$P$ from a family $G$ of available edges. For every face $s$, the missing degree on $V$
after removal is at most its previous missing degree plus the degree used by $P$ inside
$V$. If $P$ uses no $k$-set of $W$, the missing degree on $W$ does not increase at all.
No randomness, divisibility, or uniformity of $G$ and $P$ is needed.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (cover-down with protected inner
levels; degree accounting derived here)][glockKuhnLoOsthus2023]. -/
private theorem protected_core_accounting {n k : ℕ} (W V : Finset (Fin n)) (h : W ⊆ V)
    (G P : Finset (Finset (Fin n))) (keep : Disjoint P (W.powersetCard k)) (s : Finset (Fin n)) :
    (((V.powersetCard k \ (G \ P)).filter (s ⊆ ·)).card ≤
      ((V.powersetCard k \ G).filter (s ⊆ ·)).card + ((V.powersetCard k ∩ P).filter (s ⊆ ·)).card) ∧
    ((W.powersetCard k \ (G \ P)).filter (s ⊆ ·)).card =
      ((W.powersetCard k \ G).filter (s ⊆ ·)).card ∧
    ((W.powersetCard k \ (G \ P)).filter (s ⊆ ·)).card ≤
      ((V.powersetCard k \ G).filter (s ⊆ ·)).card := by
  have eq : V.powersetCard k \ (G \ P) = (V.powersetCard k \ G) ∪ (V.powersetCard k ∩ P) := by
    ext; grind
  have ww : W.powersetCard k \ (G \ P) = W.powersetCard k \ G := Finset.Subset.antisymm
    (protected_holes Finset.Subset.rfl G P keep) (Finset.sdiff_subset_sdiff Finset.Subset.rfl
      Finset.sdiff_subset)
  refine ⟨?_, congrArg (fun H : Finset (Finset (Fin n)) ↦ (H.filter (s ⊆ ·)).card) ww,
    Finset.card_le_card (Finset.filter_subset_filter _ (protected_holes h G P keep))⟩
  rw [eq, Finset.filter_union]; exact Finset.card_union_le _ _

/-- **Cover-down condition with a protected deeper core.** For natural $k,d,t,m,C$ take
$W\subseteq V\subseteq U$ with $d|W|\le|V|$, $m\le|V|$, $d|V|\le|U|$, and either $|V|=\lfloor
|U|/d\rfloor$ or $|V|=m$ and $|U|<d^2m$. The $k$-graph $G$ on $U$ has edge count divisible by
$2k$, vertex degrees divisible by $k$, and missing degree through every $(k-1)$-set at most
$\lfloor |U|/t\rfloor$ on $U$ and $C$ on $V$. The condition requires a tight double cycle packing
in $G$ covering every edge outside $V$, using no edge entirely in $W$, and using at most $\lfloor
|V|/t\rfloor-C$ inner edges through each $(k-1)$-set. All subtractions saturate at zero. Neither
$d$ nor $t$ is assumed positive in this definition; a natural quotient with zero denominator is
zero.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down with protected inner levels; local sufficient condition)][glockKuhnLoOsthus2023].
-/
@[expose] public def ProtectedCoverDown (k d t m C : ℕ) : Prop :=
  ∀ n : ℕ, ∀ U V W : Finset (Fin n), W ⊆ V → V ⊆ U → d * W.card ≤ V.card → m ≤ V.card →
    d * V.card ≤ U.card → (V.card = U.card / d ∨ (V.card = m ∧ U.card < d * (d * m))) →
    ∀ G ⊆ U.powersetCard k, 2 * k ∣ G.card → (∀ x, k ∣ (G.filter (x ∈ ·)).card) →
    (∀ s : Finset (Fin n), s.card = k - 1 →
      ((U.powersetCard k \ G).filter (s ⊆ ·)).card ≤ U.card / t) →
    (∀ s : Finset (Fin n), s.card = k - 1 → ((V.powersetCard k \ G).filter (s ⊆ ·)).card ≤ C) →
    ∃ P ⊆ G, HasCyclePartition k P ∧ G \ P ⊆ V.powersetCard k ∧ Disjoint P (W.powersetCard k) ∧
      ∀ s : Finset (Fin n), s.card = k - 1 →
        ((V.powersetCard k ∩ P).filter (s ⊆ ·)).card ≤ V.card / t - C

private theorem choose_next {n d m : ℕ} (hd : 2 ≤ d) (D U : Finset (Fin n))
    (hD : D.card = m) (hu : D ⊆ U) (hs : d * m ≤ U.card) :
    ∃ V, D ⊆ V ∧ V ⊆ U ∧ d * V.card ≤ U.card ∧
      (V.card = U.card / d ∨ (V.card = m ∧ U.card < d * (d * m))) ∧
      (V.card = m ∨ d * m ≤ V.card) := by
  by_cases h : U.card < d * (d * m)
  · exact ⟨D, Finset.Subset.rfl, hu, hD ▸ hs, Or.inr ⟨hD, h⟩, Or.inl hD⟩
  · have h₁ : d * m ≤ U.card / d := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [Nat.mul_comm]; omega)
    have h₂ := (Nat.le_mul_of_pos_left m (by omega : 0 < d)).trans h₁
    obtain ⟨V, hV, hU, he⟩ := Finset.exists_subsuperset_card_eq hu (hD ▸ h₂) (Nat.div_le_self _ _)
    exact ⟨V, hV, hU, he ▸ Nat.mul_div_le .., Or.inl he, Or.inr (he ▸ h₁)⟩

private theorem iterate_protected {n k d t m C : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) (ht : 0 < t)
    (hm : 0 < m) (hbudget : C * t ≤ m) (step : ProtectedCoverDown k d t m C)
    (D U V : Finset (Fin n)) (hD : D.card = m) (hdv : D ⊆ V) (hvu : V ⊆ U)
    (hratio : d * V.card ≤ U.card) (hshape : V.card = U.card / d ∨
      (V.card = m ∧ U.card < d * (d * m))) (hnext : V.card = m ∨ d * m ≤ V.card)
    (G : Finset (Finset (Fin n))) (hG : G ⊆ U.powersetCard k) (he : 2 * k ∣ G.card)
    (hv : ∀ x, k ∣ (G.filter (x ∈ ·)).card)
    (outer : ∀ s : Finset (Fin n), s.card = k - 1 → loss k U G s ≤ U.card / t)
    (inner : ∀ s : Finset (Fin n), s.card = k - 1 → loss k V G s ≤ C) :
    ∃ H ⊆ G, H ⊆ D.powersetCard k ∧ 2 * k ∣ H.card ∧ (∀ x, k ∣ (H.filter (x ∈ ·)).card) ∧
      HasCyclePartition k (G \ H) := by
  classical
  have hmin : m ≤ V.card := hD ▸ Finset.card_le_card hdv
  by_cases last : V.card = m
  · have eqV : D = V := Finset.eq_of_subset_of_card_le hdv (by omega)
    obtain ⟨P, hp, pp, stay, _, _⟩ := step n U V ∅ (Finset.empty_subset _) hvu (by simp)
      hmin hratio hshape G hG he hv outer inner
    obtain ⟨ce, cv⟩ := divisibility_after_cycle_packing hk G P hp pp he hv
    refine ⟨G \ P, Finset.sdiff_subset, eqV ▸ stay, ce, cv, ?_⟩
    rwa [show G \ (G \ P) = P by ext; grind]
  · obtain ⟨W, hdw, hwv, ratio, shape, nextStep⟩ := choose_next hd D V hD hdv
      (hnext.resolve_left last)
    obtain ⟨P, hp, pp, stay, keep, spent⟩ := step n U V W hwv hvu ratio hmin hratio hshape
      G hG he hv outer inner
    obtain ⟨ce, cv⟩ := divisibility_after_cycle_packing hk G P hp pp he hv
    have okBudget : C ≤ V.card / t := (Nat.le_div_iff_mul_le ht).mpr (hbudget.trans hmin)
    have bounds (s : Finset (Fin n)) := protected_core_accounting W V hwv
      G P keep s
    have parent (s : Finset (Fin n)) (hs : s.card = k - 1) : loss k V (G \ P) s ≤ V.card / t :=
      (bounds s).1.trans ((Nat.add_le_add (inner s hs) (spent s hs)).trans
        (by omega))
    obtain ⟨H, hH, hloc, hcard, hvertex, tail⟩ := iterate_protected hk hd ht hm hbudget step D V W
      hD hdw hwv ratio shape nextStep (G \ P) stay ce cv parent
      (fun s hs ↦ (bounds s).2.2.trans (inner s hs))
    have dj : Disjoint P ((G \ P) \ H) := Finset.disjoint_left.mpr fun _ he hh ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).2 he
    have eq : P ∪ ((G \ P) \ H) = G \ H := by ext; grind
    exact ⟨H, hH.trans Finset.sdiff_subset, hloc, hcard, hvertex,
      eq ▸ cycle_partition_pair pp tail dj⟩
termination_by U.card
decreasing_by
  have lt := Nat.mul_le_mul_right V.card hd
  omega

/-- **Universal cycles from protected-core cover-down.** Suppose that for every $k\ge3$
and every original missing-degree bound $C$ there are $d\ge2$, $t>0$, $m>0$ with $Ct\le m$
satisfying the cover-down condition with a protected deeper core. Then for every $k$ and
all sufficiently large $n$ with $k\mid\binom{n-1}{k-1}$ there is a cyclic word enumerating
the $k$-subsets exactly once. The finite terminal absorber is placed outside the first inner
level, except for its terminal roots. Its size does not enter the bound $C$ at any inner
level. Subtraction in the binomial coefficient is truncated at zero.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: spanning walks and cycle
decomposition)][glockJoosKuhnOsthus2020]; [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence
of designs via iterative absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design
and absorption framework; here: protected-level iteration)][glockKuhnLoOsthus2023]. -/
public theorem universal_cycles_of_protected_cover_down
    (cover : ∀ k : ℕ, 3 ≤ k → ∀ C : ℕ, ∃ d t m : ℕ, 2 ≤ d ∧ 0 < t ∧ 0 < m ∧ C * t ≤ m ∧
      ProtectedCoverDown k d t m C) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ∣ (n - 1).choose (k - 1) →
      ∃ c : Fin (n.choose k) → Fin n, ∀ hp : 0 < n.choose k,
        let e := fun i : Fin (n.choose k) ↦ Finset.univ.image fun j : Fin k ↦
          c ⟨(i.val + j.val) % n.choose k, Nat.mod_lt _ hp⟩
        (∀ i, (e i).card = k) ∧ ∀ S : Finset (Fin n), S.card = k → ∃! i, e i = S := by
  classical
  apply universal_cycles_of_bounded_deletion_decompositions
  intro k hk C
  obtain ⟨d, t, m, hd, ht, hm, bud, step⟩ := cover k hk C
  obtain ⟨a, N, plant⟩ := terminal_absorber_after_deletion k m C (by omega)
  refine ⟨(d * m + N) * d + (C + a) * t + 1, ?_⟩
  intro n hn B sub deg
  let U := (Finset.univ : Finset (Fin n))
  let K := U.powersetCard k
  let G := K \ B
  have hU : U.card = n := by simp [U]
  have hscale : d * m + N ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  obtain ⟨V, hVU, hvsize⟩ := Finset.exists_subset_card_eq (s := U) (n := n / d)
    (by rw [hU]; exact Nat.div_le_self n d)
  have hlower := Nat.le_mul_of_pos_left m (by omega : 0 < d)
  obtain ⟨D, hdv, hD⟩ := Finset.exists_subset_card_eq (s := V) (n := m) (by omega)
  have ratio : d * V.card ≤ U.card := by rw [hU, hvsize]; exact Nat.mul_div_le ..
  have room : N ≤ (U \ V).card := by
    rw [Finset.card_sdiff_of_subset hVU]
    have hh := Nat.mul_le_mul_right V.card hd
    omega
  obtain ⟨A, hA, _, fresh, maxDel, hp, absorb⟩ := plant n (by omega) B D (U \ V) hD
    (Finset.disjoint_left.mpr fun x hx h ↦ (Finset.mem_sdiff.mp hx).2 (hdv h)) room deg
  change A ⊆ G at hA
  change (2 * k ∣ G.card) → (∀ x, k ∣ (G.filter (x ∈ ·)).card) → _
  intro size vs
  obtain ⟨ce, cv⟩ := divisibility_after_cycle_packing (by omega) G A hA hp size vs
  have miss : K \ (G \ A) = B ∪ A := by ext; dsimp only [G]; grind
  have noInner : Disjoint A (V.powersetCard k) := Finset.disjoint_left.mpr fun e he hin ↦ by
    obtain ⟨x, hx, away⟩ := (fresh e he).2
    exact (Finset.mem_sdiff.mp away).2 ((Finset.mem_powersetCard.mp hin).1 hx)
  have bounded : C + a ≤ U.card / t := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have inner (s : Finset (Fin n)) (hs : s.card = k - 1) : loss k V (G \ A) s ≤ C := by
    apply (Finset.card_le_card (Finset.filter_subset_filter _ (protected_holes hVU G A
      (by exact noInner)))).trans
    change ((K \ (K \ B)).filter (s ⊆ ·)).card ≤ C
    rw [show K \ (K \ B) = B by ext; grind]
    exact deg s hs
  obtain ⟨H, hH, loc, hcard, dv, part⟩ := iterate_protected (by omega) hd ht hm bud step D U V hD
    hdv hVU ratio (Or.inl (by rw [hvsize, hU])) (Or.inr (by omega)) (G \ A)
    (Finset.sdiff_subset.trans Finset.sdiff_subset) ce cv (fun s hs ↦ by
      change ((K \ (G \ A)).filter (s ⊆ ·)).card ≤ _
      rw [miss]; exact (maxDel s hs).trans bounded) inner
  have dis : Disjoint ((G \ A) \ H) (A ∪ H) := Finset.disjoint_left.mpr fun _ h h' ↦
    (Finset.mem_union.mp h').elim (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
      (Finset.mem_sdiff.mp h).2
  have all := cycle_partition_pair part (absorb H loc hcard dv) dis
  have eq : ((G \ A) \ H) ∪ (A ∪ H) = G := by ext; grind
  change HasCyclePartition k G
  rwa [eq] at all

end MathlibExt.Combinatorics.UniversalCycles
