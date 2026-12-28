/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SquareWitness
public import MathlibExt.Combinatorics.FourFiveColouring.DuplicateCharge
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Initial codegrees of the alternating-square conflict system. Pinning one, two or three
gadgets has a different effect on the four possible vertex positions and two ink positions. -/

@[expose] public section

namespace FourFiveColouring

namespace SquareCodegrees

open Finset MarkedTriangleIncidence RequestRows AlternatingSquare

private def nx (i : Fin 4) : Fin 4 := i + 1
private def tone (i : Fin 4) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
private def vertPins (D : Finset (Fin 4)) := D ∪ D.image nx
private def tonePins (D : Finset (Fin 4)) := D.image tone
private def freeExp {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (a : ℕ) :=
  ∑ i : ι, if i ∈ S then 0 else a

/-- **Power of the vertex count for pinned squares.** The exponent is $9$ for one pin, $5$ for two
pins and $2$ otherwise.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def exponent (m : ℕ) := if m = 1 then 9 else if m = 2 then 5 else 2

private theorem mask_budget : ∀ D : Finset (Fin 4), 1 ≤ D.card → D.card ≤ 3 →
    freeExp (vertPins D) 1 + freeExp (tonePins D) 1 + freeExp D 2 ≤ exponent D.card := by decide

private theorem pi_bound {ι X : Type*} [Fintype ι] [DecidableEq ι] (D : Finset ι)
    (f : ι → Finset X) (n a : ℕ) (hf : ∀ i, (f i).card ≤ 9 * n ^ (if i ∈ D then 0 else a)) :
    (Fintype.piFinset f).card ≤ 9 ^ Fintype.card ι * n ^ freeExp D a := by
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ i, 9 * n ^ (if i ∈ D then 0 else a) := prod_le_prod fun i _ => hf i
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum]; rfl

private theorem arm_count {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) (x y : V) (i : C) :
    ((chart V C).arm H x y i).card ≤ 6 * Fintype.card V ^ 2 := by
  classical
  let G := chart V C
  let u : Finset V ⊕ (V × C) := .inl {x,y}
  let v : Finset V ⊕ (V × C) := .inr (x,i)
  refine (card_le_card (t := H.filter fun a => u ∈ G.support a ∧ v ∈ G.support a) ?_).trans
    (support_codegree H hk (by exact Sum.inl_ne_inr))
  intro a ha
  obtain ⟨hE,hi⟩ := mem_filter.mp ha
  obtain ⟨hH,hxy,hx,hy⟩ := mem_filter.mp hE
  exact mem_filter.mpr ⟨hH,inl_mem_disjSum.mpr (mem_powersetCard.mpr
    ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_pair hxy⟩),inr_mem_disjSum.mpr
    (hi ▸ G.uses a x hx y hy hxy)⟩

private def poolV {V C : Type*} [DecidableEq V] (P : Finset (Label V C)) := P.biUnion Label.triangle
private def poolC {V C : Type*} [DecidableEq C] (P : Finset (Label V C)) :=
  P.biUnion SquareWitness.inks

private def domain {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] (D : Finset ι)
    (P : Finset X) :=
  Fintype.piFinset (fun i => if i ∈ D then P else univ : ι → Finset X)

private def packed {V C : Type*} [DecidableEq V] [DecidableEq C] (H P : Finset (Label V C))
    (D : Finset (Fin 4)) (v : Fin 4 → V) (c : Fin 2 → C) :=
  Fintype.piFinset (fun i => if i ∈ D then P else (chart V C).arm H (v i) (v (nx i)) (c (tone i)))

private def cover {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H P : Finset (Label V C)) (D : Finset (Fin 4)) : Finset (Finset (Label V C)) :=
  (domain (vertPins D) (poolV P)).biUnion fun v => (domain (tonePins D) (poolC P)).biUnion fun c =>
    (packed H P D v c).image fun g => univ.image g

private theorem card_domain {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] (D : Finset ι)
    (P : Finset X) {n : ℕ} (hn : Fintype.card X ≤ n) (hP : P.card ≤ 9) :
    (domain D P).card ≤ 9 ^ Fintype.card ι * n ^ freeExp D 1 := by
  apply pi_bound
  intro i
  by_cases hi : i ∈ D <;> simp [hi] <;> omega

private theorem card_cover {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H P : Finset (Label V C)) (D : Finset (Fin 4)) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) (hp : P.card ≤ 3) (hl : 1 ≤ D.card) (hd : D.card ≤ 3) :
    (cover H P D).card ≤ 9 ^ 10 * Fintype.card V ^ exponent D.card := by
  let n := Fintype.card V
  have hv : (poolV P).card ≤ 9 := (card_biUnion_le_card_mul _ _ 3
    (fun e _ => e.three.le)).trans (by omega)
  have hc : (poolC P).card ≤ 9 := (card_biUnion_le_card_mul _ _ 2
    (fun e _ => (card_le_two : (SquareWitness.inks e).card ≤ 2))).trans (by omega)
  let iv := freeExp (vertPins D) 1
  let ic := freeExp (tonePins D) 1
  let ig := freeExp D 2
  have hvv : (domain (vertPins D) (poolV P)).card ≤ 9 ^ 4 * n ^ iv :=
    (card_domain _ _ (le_refl n) hv).trans_eq (by rw [Fintype.card_fin])
  have hcc : (domain (tonePins D) (poolC P)).card ≤ 9 ^ 2 * n ^ ic :=
    (card_domain _ _ hk hc).trans_eq (by rw [Fintype.card_fin])
  have hgg (v : Fin 4 → V) (c : Fin 2 → C) : (packed H P D v c).card ≤ 9 ^ 4 * n ^ ig := by
    apply (pi_bound D _ n 2 ?_).trans_eq (by rw [Fintype.card_fin])
    intro i
    by_cases hi : i ∈ D
    · simp [hi]; omega
    · simp only [hi,ite_false]
      exact (arm_count H hk ..).trans (Nat.mul_le_mul_right _ (by decide : 6 ≤ 9))
  obtain hb := mask_budget D hl hd
  calc
    _ ≤ (9 ^ 4 * n ^ iv) * ((9 ^ 2 * n ^ ic) * (9 ^ 4 * n ^ ig)) := by
      apply (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ hvv)
      intro v _
      apply (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ hcc)
      intro c _
      exact card_image_le.trans (hgg v c)
    _ = 9 ^ 10 * n ^ (iv + ic + ig) := by simp only [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hb)

private theorem in_cover {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {H P S : Finset (Label V C)} (hs : S ∈ system H) (hp : P ⊆ S) :
    ∃ D ∈ (univ : Finset (Fin 4)).powersetCard P.card, S ∈ cover H P D := by
  classical
  obtain ⟨hh,hS⟩ := mem_filter.mp hs
  have hSH := (mem_powersetCard.mp hh).1
  obtain ⟨v,g,i,j,_,hset,_,h₀,h₁,h₂,h₃⟩ := hS
  let c : Fin 2 → C := ![i,j]
  have paint (t : Fin 4) : paints (g t) (v t) (v (nx t)) (c (tone t)) := by
    fin_cases t <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  let D := univ.filter (fun t : Fin 4 => g t ∈ P)
  have eq : D.image g = P := by
    apply Finset.ext
    intro u
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ht).2
    · intro h
      obtain ⟨t,_,rfl⟩ := mem_image.mp (hset ▸ hp h)
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hD : D.card = P.card := by rw [← eq,card_image_of_injective _ g.injective]
  have gmem {t : Fin 4} (h : t ∈ D) := (mem_filter.mp h).2
  refine ⟨D,mem_powersetCard.mpr ⟨subset_univ _,hD⟩,?_⟩
  apply mem_biUnion.mpr ⟨⇑v,Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro t
    by_cases ht : t ∈ vertPins D
    · rw [ite_eq_left ht]
      rcases mem_union.mp ht with h | h
      · exact mem_biUnion.mpr ⟨g t,gmem h,(paint t).2.1⟩
      · obtain ⟨s,hm,rfl⟩ := mem_image.mp h
        exact mem_biUnion.mpr ⟨g s,gmem hm,(paint s).2.2.1⟩
    · simp [ht]
  apply mem_biUnion.mpr ⟨c,Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro a
    by_cases ht : a ∈ tonePins D
    · rw [ite_eq_left ht]
      obtain ⟨t,hm,rfl⟩ := mem_image.mp ht
      apply mem_biUnion.mpr ⟨g t,gmem hm,?_⟩
      rw [← (paint t).2.2.2]
      simp only [SquareWitness.inks,chart]
      split <;> simp
    · simp [ht]
  refine mem_image.mpr ⟨⇑g,Fintype.mem_piFinset.mpr ?_,hset.symm⟩
  intro t
  by_cases ht : t ∈ D
  · simpa [ht] using gmem ht
  · simp only [ht,ite_false]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hSH (hset ▸ mem_image.mpr ⟨t,mem_univ _,rfl⟩),
      (paint t).1,(paint t).2.1,(paint t).2.2.1⟩,(paint t).2.2.2⟩

/-- **Squares containing specified labels.** On $n>0$ vertices with at most $n$ colours, if $1\leq
m\leq3$ labels are prescribed, the number of squares containing all of them in a given catalogue
is at most $16\cdot9^{10}n^{a_m}$ with $(a_1,a_2,a_3)=(9,5,2)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem pinned_squares {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H P : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    (hp₁ : 1 ≤ P.card) (hp₃ : P.card ≤ 3) : (DuplicateDiagrams.link (system H) P).card ≤
      (16 * 9 ^ 10) * Fintype.card V ^ exponent P.card := by
  classical
  let Ds := (univ : Finset (Fin 4)).powersetCard P.card
  have sub : DuplicateDiagrams.link (system H) P ⊆ Ds.biUnion (cover H P) := fun _ h =>
    mem_biUnion.mpr (in_cover (mem_filter.mp h).1 (mem_filter.mp h).2)
  have hnum : Ds.card ≤ 16 := by
    have hsub : Ds ⊆ (univ : Finset (Fin 4)).powerset := fun _ _ => mem_powerset.mpr (subset_univ _)
    exact (card_le_card hsub).trans_eq (by decide)
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ ?_).trans
    ((Nat.mul_le_mul_right _ hnum).trans_eq (Nat.mul_assoc ..).symm))
  intro D hD
  have eq := (mem_powersetCard.mp hD).2
  exact eq ▸ card_cover H P D hk hn hp₃ (by omega) (by omega)

/-- **Absolute counting coefficient.** The absolute coefficient in the square codegree bounds is
$L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def constant : ℕ := 16 * 9 ^ 10

/-- **Rooted link profile of square conflicts.** At pin sizes $j=0,1,2$, use respectively
$L_0n^9,L_0n^5,L_0n^2$, with $L_0=16\cdot9^{10}$. At size three use one and at greater sizes use
zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def linkProfile (n j : ℕ) :=
  if j ≤ 2 then constant * n ^ exponent (j + 1) else if j = 3 then 1 else 0

/-- **Pin bounds for triples at one root.** On $n>0$ vertices with at most $n$ colours, the number
of triples at a fixed root containing every member of $P$ is at most the rooted link profile at
pin size $|P|$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem rooted_profile {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    (e : Label V C) (P : Finset (Label V C)) :
    (DuplicateDiagrams.link (DuplicateDiagrams.triples (system H) e) P).card ≤
      linkProfile (Fintype.card V) P.card := by
  classical
  let F := DuplicateDiagrams.triples (system H) e
  let J := DuplicateDiagrams.link F P
  by_cases hem : J.Nonempty
  · obtain ⟨r,hr⟩ := hem
    have hrF := (mem_filter.mp hr).1
    have unif := DuplicateDiagrams.triples_uniform (system H) (fun _ h => uniform H h) e
    have h₃ := (card_le_card (mem_filter.mp hr).2).trans_eq (unif r hrF)
    by_cases hp : P.card ≤ 2
    · have hne : e ∉ P := by
        obtain ⟨T,_,heq⟩ := mem_image.mp hrF
        exact fun h => (notMem_erase e T) (heq ▸ (mem_filter.mp hr).2 h)
      have hi := card_insert_of_notMem hne
      have sub : J ⊆ (DuplicateDiagrams.link (system H) (insert e P)).image (·.erase e) := by
        intro s hs
        obtain ⟨hf,hP⟩ := mem_filter.mp hs
        obtain ⟨T,hT,rfl⟩ := mem_image.mp hf
        obtain ⟨hB,he⟩ := mem_filter.mp hT
        exact mem_image.mpr ⟨T,mem_filter.mpr
          ⟨hB,insert_subset he (hP.trans (erase_subset ..))⟩,rfl⟩
      simpa only [J,F,linkProfile,ite_eq_left hp,hi,constant] using
        (card_le_card sub).trans (card_image_le.trans (pinned_squares H (insert e P) hk hn
          (by omega) (by omega)))
    · have heq : P.card = 3 := by omega
      have sub : J ⊆ {P} := by
        intro s hs
        obtain ⟨hf,hsub⟩ := mem_filter.mp hs
        exact mem_singleton.mpr (eq_of_subset_of_card_le hsub (by rw [unif s hf,heq])).symm
      exact (card_le_card sub).trans_eq (by simp [linkProfile,heq])
  · change J.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
    exact Nat.zero_le _

/-- **Improvement at one or two pins.** For $j=1,2$, the rooted link profile at $j$, multiplied by
$n$, is at most $L_0(n^3)^{3-j}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem profile_saving (n j : ℕ) (ha : 1 ≤ j) (hb : j ≤ 2) :
    linkProfile n j * n ≤ constant * (n ^ 3) ^ (3 - j) := by
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;>
    norm_num [linkProfile,exponent] <;> ring_nf <;> omega

/-- **Uniform scale of the link profile.** For $n>0$ and $0\leq j\leq3$, the rooted link profile
is at most $L_0(n^3)^{3-j}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem profile_bound {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j ≤ 3) :
    linkProfile n j ≤ constant * (n ^ 3) ^ (3 - j) := by
  rcases (show j = 0 ∨ j = 3 ∨ (1 ≤ j ∧ j ≤ 2) by omega) with rfl | rfl | h
  · norm_num [linkProfile,exponent,pow_mul]
    ring_nf
    omega
  · norm_num [linkProfile,constant]
  · exact (Nat.le_mul_of_pos_right _ hn).trans (profile_saving n j h.1 h.2)

end SquareCodegrees

attribute [inherit_doc SquareCodegrees.exponent] SquareCodegrees.exponent.eq_1
attribute [inherit_doc SquareCodegrees.linkProfile] SquareCodegrees.linkProfile.eq_1
attribute [inherit_doc SquareCodegrees.constant] SquareCodegrees.constant.eq_1

end FourFiveColouring
