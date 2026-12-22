/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasNumeration
import MathlibExt.Combinatorics.Words.DumontThomasNegativeOffset
import MathlibExt.Combinatorics.Words.DumontThomasRightNumeration
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Reading two-sided periodic points with the seed automaton

For a substitution and a two-sided periodic point with growing left and right seeds and least
period `p`, every integer has a Dumont–Thomas complement representation. For every such
representation the seed automaton returns the letter at that integer. This extends the paper's
finite-alphabet evaluation identity to arbitrary alphabets; it does not assert finite-state
automaticity for infinite alphabets. The proof reads each admissible path directly in its finite
seed image, without recursing on the represented integer.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*,
  INTEGERS 24 (2024), Article A112, pp. 1–27, Theorem 6.1, with Lemmas 3.9 and 3.11 and
  Theorems 4.1 and 4.2. https://math.colgate.edu/~integers/y112/y112.pdf
* Jean-Marie Dumont and Alain Thomas, *Systèmes de numération et fonctions fractales relatifs
  aux substitutions*, Theoretical Computer Science 65 (2) (1989), pp. 153–169, Lemma 1.4,
  for the proper-prefix decomposition used in Lemma 3.9.
* `DumontThomasRightNumeration` supplies the proper-prefix expansion and the right-periodic
  existence theorem. `DumontThomasNumeration` supplies the automaton evaluation of a path;
  `DumontThomasNegativeOffset` supplies the left seed suffix and negative representation rule.
-/

set_option autoImplicit false

namespace MetaMathlibExt

-- Stop as soon as a period multiple covers the left offset. A neutral top block would
-- put the chosen position in the shorter image, contrary to that choice.
private theorem exists_rep_neg {A : Type*} {η : A → List A} {u : ℤ → A} {p N : ℕ}
    (hu : IsPeriodicPointWithGrowingSeed η u p) (hN : 2 ≤ N) :
    ∃ w, IsDumontThomasRep η u p (-(N : ℤ)) w := by
  have hper := hu.isTwoSidedPeriodicPoint
  have hp := hper.one_le
  let len (l : ℕ) := (morphIterate η (p * l) [u (-1)]).length
  have hdiverge : Filter.Tendsto len Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun x => ?_
    obtain ⟨L, hL⟩ := Filter.tendsto_atTop_atTop.mp hu.2.2.2 x
    refine ⟨L, fun j hj => hL _ (hj.trans ?_)⟩
    simpa only [one_mul] using Nat.mul_le_mul_right j hp
  obtain ⟨l, _, hlo, hhi⟩ := hdiverge.exists_le_lt_succ (show len 0 ≤ N - 1 by
    simp only [len, Nat.mul_zero, morphIterate_zero, List.length_singleton]; omega)
  let q := p * l
  let k := p * (l + 1)
  let L := len (l + 1)
  have hcut : k = q + p := Nat.mul_succ p l
  have hk : p ∣ k := dvd_mul_right _ _
  have hkpos : 1 ≤ k := Nat.mul_pos hp (Nat.succ_pos _)
  have hL : N ≤ L := by omega
  let m := (morphIterate η k [u (-1)]).take (L - N)
  have hm : m.length = L - N := by simp [m, L, len, k]
  obtain ⟨s, ⟨hs, _⟩, _, hword⟩ := existsUnique_letterAdmissibleSequence_of_properPrefix
    η hu.1 k hkpos m (u (-1)) (List.take_prefix _ _) (by change m.length < L; omega)
  have htop : ((List.range p).map fun i => morphIterate η (p - 1 - i) (s (k - 1 - i)).1).flatten ++
      [(s (k - p)).2] ≠ morphIterate η p [u (-1)] := by
    intro he
    let top := dtWord η (fun i => s (q + i)) p
    have htop_eq : top =
        ((List.range p).map fun i => morphIterate η (p - 1 - i) (s (k - 1 - i)).1).flatten := by
      simpa only [top, ← hcut] using dtWord_shift_eq_map η s q p
    have hwhole : top ++ [(s q).2] = morphIterate η p [u (-1)] := by
      simpa only [htop_eq, show k - p = q by omega] using he
    have hlast : (morphIterate η p [u (-1)]).getLast? = some (u (-1)) := by
      let w := morphIterate η p [u (-1)]
      have hwpos : 0 < w.length := List.length_pos_iff.mpr
        (morphIterate_singleton_ne_nil hu.1.isNonErasing p (u (-1)))
      have hw := hper.iterate_left_seed p dvd_rfl
      change w = (List.range w.length).reverse.map _ at hw
      change w.getLast? = _
      conv_lhs => rw [hw]
      simp [List.getLast?_reverse, List.head?_range, hwpos.ne']
    have hb : (s q).2 = u (-1) := by
      have e := congrArg List.getLast? hwhole
      simpa only [List.getLast?_concat, hlast, Option.some.injEq] using e
    have hlen : L = (morphIterate η q top).length + len l := by
      change (morphIterate η k [u (-1)]).length = _
      rw [hcut, Nat.add_comm q p, morphIterate_add, ← hwhole, hb, morphIterate_append,
        List.length_append]
    have hprefix_len : (morphIterate η q top).length ≤ m.length := by
      change m = dtWord η s k at hword
      rw [hword, hcut, dtWord_split, List.length_append]
      exact Nat.le_add_right _ _
    omega
  have hbound : (dtWord η s k).length + 2 ≤ L := by
    change m = dtWord η s k at hword
    rw [← hword, hm]
    omega
  refine ⟨1 :: (List.range k).reverse.map (fun j => (s j).1.length), ?_⟩
  have hvalue := IsDumontThomasRep.of_neg_offset hper hkpos hk hs htop hbound
  have heq : ((dtWord η s k).length : ℤ) - L = -(N : ℤ) := by
    change m = dtWord η s k at hword
    rw [← hword, hm]
    omega
  change IsDumontThomasRep η u p (((dtWord η s k).length : ℤ) - L) _ at hvalue
  rwa [heq] at hvalue

/-- **Two-sided periodic points are read by their seed automaton.**
Let $\eta$ be a substitution on an alphabet
$A$, and let $u : \mathbb{Z} \to A$ be a two-sided periodic point of $\eta$ whose least period
is $p$ and whose seed letters $u_{-1}$ and $u_0$ are growing ($|\eta^k(u_{-1})| \to \infty$
and $|\eta^k(u_0)| \to \infty$ as $k \to \infty$). Let $\mathcal{A}_{\eta,s}$ be the automaton
of the seed $s = u_{-1}|u_0$. Then every $n \in \mathbb{Z}$ has a Dumont–Thomas complement
representation $\mathrm{rep}_u(n)$ with respect to $\eta$, $u$ and $p$, and every word $w$ that
is such a representation of $n$ is accepted by $\mathcal{A}_{\eta,s}$ with output $u_n$.

Source claims: In the source an alphabet is a finite set (Section 2, p. 5) and the states of
$\mathcal{A}_{\eta,s}$ are the letters of $A$ and one start state (Section 6, p. 17), so
Theorem 6.1 there shows that such a two-sided periodic point is an automatic sequence for the
Dumont–Thomas complement numeration system (Section 1, p. 4).

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Theorem 6.1. -/
public theorem seedAutomaton_dumontThomasRep {A : Type*} (η : A → List A) (u : ℤ → A)
    (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (n : ℤ) :
    (∃ w, IsDumontThomasRep η u p n w) ∧
      ∀ w, IsDumontThomasRep η u p n w → seedAutomaton η (u (-1)) (u 0) w = some (u n) := by
  have hper := hu.isTwoSidedPeriodicPoint
  constructor
  · rcases lt_trichotomy n 0 with hn | rfl | hn
    · by_cases he : n = -1
      · subst n
        exact ⟨[1], isDumontThomasRep_neg_one η u p⟩
      have hN : 2 ≤ (-n).toNat := by omega
      simpa only [show -(((-n).toNat : ℕ) : ℤ) = n by omega] using exists_rep_neg hu hN
    · exact ⟨[0], isDumontThomasRep_zero η u p⟩
    · have hN : 1 ≤ n.toNat := by omega
      obtain ⟨k, s, ⟨hk, hs, htop, hpre⟩, _⟩ := dumontThomas_numeration_rightPeriodic η hu.1
        (u 0) hu.2.2.1 (fun j : ℕ => u j) (by simp) p hper.one_le hper.2.1 n.toNat hN
      exact ⟨_, (Int.toNat_of_nonneg hn.le) ▸ IsDumontThomasRep.of_pos hN hk hs htop hpre⟩
  · intro w hw
    rcases hw with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hpos | hneg)
    · rw [show [0] = 0 :: [] from rfl, seedAutomaton_zero_cons, substitutionAutomaton_nil]
    · rw [show [1] = 1 :: [] from rfl, seedAutomaton_one_cons, substitutionAutomaton_nil]
    · obtain ⟨N, k, s, hN, rfl, hk, hs, _, hpre, rfl⟩ := hpos
      have hlen : N = (dtWord η s k).length := by
        simpa only [List.length_map, List.length_range, dtWord] using
          congrArg List.length hpre
      have hkpos : 1 ≤ k := by
        by_contra! h
        have hk0 : k = 0 := by omega
        simp [hk0, dtWord] at hlen
        omega
      have hle := (hs.expansion_prefix η s (k - 1) (u 0)).length_le
      rw [Nat.sub_add_cancel hkpos] at hle
      change (dtWord η s k ++ [(s 0).2]).length ≤ _ at hle
      simp only [List.length_append, List.length_singleton, ← hlen] at hle
      have hidx : N < (morphIterate η k [u 0]).length := hle
      rw [seedAutomaton_zero_cons,
        ← morphIterate_getElem_eq_substitutionAutomaton_tail η hu.1 k hkpos (u 0) s hs,
        ← dtWord_length, ← hlen, List.getElem?_eq_getElem hidx]
      congr 1
      rw [List.getElem_of_eq (hper.iterate_right_seed k hk)]
      simp
    · obtain ⟨N, k, s, hN, rfl, hk, hNk, hs, _, hpre, rfl⟩ := hneg
      have hkpos : 1 ≤ k := by
        by_contra! h
        have hk0 : k = 0 := by omega
        simp [hk0, morphIterate_zero] at hNk
        omega
      let L := (morphIterate η k [u (-1)]).length
      have hlen : L - N = (dtWord η s k).length := by
        simpa only [List.length_map, List.length_range, dtWord, L] using
          congrArg List.length hpre
      have hidx : L - N < L := by omega
      rw [seedAutomaton_one_cons,
        ← morphIterate_getElem_eq_substitutionAutomaton_tail η hu.1 k hkpos (u (-1)) s hs,
        ← dtWord_length, ← hlen, List.getElem?_eq_getElem hidx]
      congr 1
      rw [List.getElem_of_eq (hper.iterate_left_seed k hk)]
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      congr 1
      change -1 - ((L - 1 - (L - N) : ℕ) : ℤ) = -(N : ℤ)
      omega

end MetaMathlibExt
