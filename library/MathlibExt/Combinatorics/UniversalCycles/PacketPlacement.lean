/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ReserveCover
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Joint placement of bounded packets with root-local window traces
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def fiber {I : Type*} {V : I → Type*} (i : I) : V i ↪ Sigma V :=
  ⟨Sigma.mk i, sigma_mk_injective⟩

private theorem budget_for_packets {k h a t : ℕ} (hk : 0 < k) (kh : k ≤ h) (hh : 2 ≤ h)
    (ha : 0 < a) (ht : 0 < t) : ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N,
      ∃ B q : ℕ, h ≤ B ∧ 0 < q ∧ 2 * B ≤ n / t ∧
        h * h + h * 2 ^ (k - 1) * (2 * k * q + 2 * B * k) < n / a ∧
        ∀ j ≤ k - 1, h * (n ^ (k - 1 - j) * (n / d)) ≤ 2 * B * q ^ (k - 1 - j) := by
  obtain ⟨d, N, hd, scale⟩ := sparse_extension_budgets h a t hh ha ht
  refine ⟨d, N, hd, fun n hn ↦ ?_⟩
  obtain ⟨B, q, _, hb, hq, limit, room, bound⟩ := scale n hn
  have h2 : h ≤ 2 * h := by omega
  refine ⟨B, q, hb, hq, limit, lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul h2 h2)
    (Nat.mul_le_mul (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.add_le_add (Nat.mul_le_mul_right q (by omega)) (Nat.mul_le_mul_left _ kh)))) room,
    fun j hj ↦ ?_⟩
  have sub : h - 1 - (h - 1 - (k - 1 - j)) = k - 1 - j := by omega
  have l := bound (h - 1 - (k - 1 - j)) (Nat.sub_le ..)
  rw [sub] at l; exact (Nat.mul_le_mul_right _ h2).trans l

/-- **Simultaneous sparse placement of root-local packets.** Fix $k,a,t>0$ and $h\ge\max(k,2)$.
There are $d>0,N$ valid for $n\ge N$. Each packet has at most $h$ vertices and at most $h$
windows of size $k$. Labels are prescribed injectively within each packet's fixed positions. The
fixed part of each window maps into an assigned $k$-root, and fully fixed windows in different
packets have different images. Root families of distinct packets are disjoint and their union has
maximum $(k-1)$-degree at most $\lfloor n/d\rfloor$. For each family of at most $h$ sets of size
$k-1$, require at least $\lfloor n/a\rfloor$ letters of the pool whose insertion in every set
gives a host edge. There are injective packet embeddings extending the fixed labels and putting
new letters in the pool. Not-wholly-fixed windows map to the host, window images from distinct
packets are disjoint as edge families, and their union has maximum $(k-1)$-degree at most
$\lfloor n/t\rfloor$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted embeddings; simultaneous packet placement with sparse
traces)][glockKuhnLoOsthus2023]. -/
public theorem sparse_packet_placement (k h a t : ℕ) (hk : 0 < k) (kh : k ≤ h) (hh : 2 ≤ h)
    (ha : 0 < a) (ht : 0 < t) : ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (I : Type) [Fintype I]
      (V : I → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
      (F : ∀ i, Finset (Finset (V i))) (D : ∀ i, Finset (V i)) (f : ∀ i, V i → Fin n)
      (L : I → Finset (Finset (Fin n))) (U : Finset (Fin n)) (G : Finset (Finset (Fin n))),
      (∀ i, Fintype.card (V i) ≤ h ∧ (F i).card ≤ h) → (∀ i, ∀ e ∈ F i, e.card = k) →
      (∀ i, Set.InjOn (f i) (D i)) → (∀ i j, i ≠ j → Disjoint (L i) (L j)) →
      (∀ i, ∀ e ∈ L i, e.card = k) → (∀ i, ∀ e ∈ F i, ∃ l ∈ L i, (e ∩ D i).image (f i) ⊆ l) →
      (∀ i j, ∀ e ∈ F i, ∀ b ∈ F j, e ⊆ D i → b ⊆ D j → e.image (f i) = b.image (f j) → i = j) →
      (∀ s : Finset (Fin n), s.card = k - 1 →
        ((Finset.univ.biUnion L).filter (s ⊆ ·)).card ≤ n / d) →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ h → (∀ s ∈ T, s.card = k - 1) →
        n / a ≤ (U.filter fun y ↦ ∀ s ∈ T, insert y s ∈ G).card) →
      ∃ g : ∀ i, V i ↪ Fin n, (∀ i, ∀ x ∈ D i, g i x = f i x) ∧ (∀ i x, x ∉ D i → g i x ∈ U) ∧
        (∀ i, ∀ e ∈ F i, ¬e ⊆ D i → e.image (g i) ∈ G) ∧
        (∀ i j, i ≠ j → Disjoint ((F i).image (Finset.image (g i)))
          ((F j).image (Finset.image (g j)))) ∧ ∀ s : Finset (Fin n), s.card = k - 1 →
            ((Finset.univ.biUnion fun i ↦ (F i).image (Finset.image (g i))).filter (s ⊆ ·)).card ≤
              n / t := by
  classical
  obtain ⟨d,N,hd,scale⟩ := budget_for_packets hk kh hh ha ht
  refine ⟨d,N,hd,?_⟩
  intro n hn I fi V fv dv F D f L U G sizes ranks fixed distinct uniform trace old rootDegree supply
  obtain ⟨B, q, hB, hq, limit, room, budget⟩ := scale n hn
  let J := (i : I) × ↥(F i)
  let X (j : J) := j.2.val.image (fiber j.1)
  let near (p : Sigma V) := Finset.univ.image (fiber (V := V) p.1)
  let prescribed := Finset.univ.filter (fun p : Sigma V ↦ p.2 ∈ D p.1)
  let label (p : Sigma V) := f p.1 p.2
  have nm (p b : Sigma V) : b ∈ near p ↔ b.1 = p.1 := by
    rcases p with ⟨i,p⟩; rcases b with ⟨j,b⟩
    exact ⟨fun h ↦ by
      obtain ⟨z, _, eq⟩ := Finset.mem_image.mp h; exact (congrArg Sigma.fst eq).symm,
      fun eq ↦ by change j = i at eq; subst j; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
  have loc {j : J} {p : Sigma V} (hp : p ∈ X j) : p.1 = j.1 := by
    obtain ⟨_, _, eq⟩ := Finset.mem_image.mp hp; exact (congrArg Sigma.fst eq).symm
  have liftX (j : J) : (X j).image label = j.2.val.image (f j.1) := by
    dsimp only [X]; rw [Finset.image_image]; rfl
  have fixedX (j : J) : X j ⊆ prescribed ↔ j.2.val ⊆ D j.1 := by
    constructor
    · exact fun inc x hx ↦ (Finset.mem_filter.mp (inc (Finset.mem_image_of_mem _ hx))).2
    · intro inc x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inc hv⟩
  have nonempty (j : J) := Finset.card_pos.mp (hk.trans_eq (ranks _ _ j.2.property).symm)
  have inject : Function.Injective X := by
    rintro ⟨i,e⟩ ⟨j,b⟩ eq
    obtain ⟨x, hx⟩ := nonempty ⟨i,e⟩
    have here : (⟨i,x⟩ : Sigma V) ∈ X ⟨j,b⟩ := eq ▸ Finset.mem_image_of_mem (fiber i) hx
    have ij : i = j := loc here
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (Finset.image_injective (fiber i).injective eq))
  have count (i : I) (T : Finset J) (only : ∀ j ∈ T, j.1 = i) : T.card ≤ (F i).card := by
    have inc : T ⊆ Finset.univ.image (Sigma.mk i) := by
      rintro ⟨j,u⟩ hj; have eq := only _ hj; change j = i at eq; subst j
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (by simp))
  have global (s : Finset (Fin n)) (hs : s.card ≤ k-1) :
      (Finset.univ.filter fun j ↦ s ⊆ (X j ∩ prescribed).image label).card ≤
        2 * B * q ^ (k - 1 - s.card) := by
    let hit := Finset.univ.filter fun i ↦ ∃ e ∈ L i, s ⊆ e
    let eligible := (Finset.univ.biUnion L).filter (s ⊆ ·)
    have small : hit.card ≤ eligible.card := by
      have find (i : ↥hit) := (Finset.mem_filter.mp i.property).2
      choose l has yes using find
      rw [← Fintype.card_coe, ← Finset.card_univ]
      exact Finset.card_le_card_of_injOn l (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨i.val,Finset.mem_univ _,has i⟩,yes i⟩) (fun i _ j _ eq ↦ Subtype.ext (by
          by_contra ne; exact Finset.disjoint_left.mp (distinct _ _ ne) (has i) (eq.symm ▸ has j)))
    have cover : (Finset.univ.filter fun j ↦ s ⊆ (X j ∩ prescribed).image label) ⊆
        hit.biUnion (fun i ↦ Finset.univ.image (Sigma.mk i)) := by
      intro j hj; obtain ⟨e, inL, includes⟩ := trace _ _ j.2.property
      refine Finset.mem_biUnion.mpr ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        e, inL, (Finset.mem_filter.mp hj).2.trans (Finset.Subset.trans ?_ includes)⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ j.2)⟩
      intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨atX, atD⟩ := Finset.mem_inter.mp hp
      obtain ⟨v, vx, rfl⟩ := Finset.mem_image.mp atX
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨vx,(Finset.mem_filter.mp atD).2⟩)
    have fibreSize (i : I) : (Finset.univ.image (fun u : ↥(F i) ↦ (⟨i,u⟩ : J))).card ≤ h :=
      Finset.card_image_le.trans (by simpa using (sizes i).2)
    have sum := Finset.sum_le_sum (s := hit) (fun i _ ↦ fibreSize i)
    have deg := degree_bound_from_codegree hk (Finset.univ.biUnion L) (fun e he ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he; exact uniform _ _ hi) rootDegree s hs
    apply (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans (sum.trans ?_))
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    exact (Nat.mul_le_mul_left h (small.trans deg)).trans (budget s.card hs)
  have rank : k - 1 + 1 = k := by omega
  obtain ⟨w,keep,pool,host,localInj,unique,load⟩ := bounded_template_completion (m := h) X near
    inject (fun j ↦ (Finset.card_image_of_injective _ (fiber j.1).injective).trans
      ((ranks _ _ j.2.property).trans rank.symm)) (fun p ↦ (count p.1 _ (fun j hj ↦
        (loc (Finset.mem_filter.mp hj).2).symm)).trans (sizes _).2) (fun j p hp v hv ↦
          (nm p v).mpr ((loc hv).trans (loc hp).symm))
    (fun p v hv ↦ (nm v p).mpr ((nm p v).mp hv).symm)
    (fun p ↦ Finset.card_image_le.trans (by simpa using (sizes p.1).1)) (rank ▸ kh) hB hq U G
    (fun T short rt ↦ by rw [rank]; exact room.trans_le (supply T short rt)) prescribed label
    (fun p ↦ by
      rintro ⟨i,u⟩ hu ⟨j,v⟩ hv eq
      have ip : i = p.1 := (nm ..).mp (Finset.mem_inter.mp hu).1
      have jp : j = p.1 := (nm ..).mp (Finset.mem_inter.mp hv).1
      have ij := ip.trans jp.symm; clear ip jp; subst j
      exact congrArg (Sigma.mk i) (fixed i (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2 eq)) (fun i j hi hj eq ↦ by
      rw [liftX,liftX] at eq
      have ij := old _ _ _ i.2.property _ j.2.property ((fixedX i).mp hi) ((fixedX j).mp hj) eq
      obtain ⟨i,e⟩ := i; obtain ⟨j,b⟩ := j; dsimp only at ij eq; subst j
      exact congrArg (Sigma.mk i) (Subtype.ext (Finset.image_injOn_powerset_of_injOn (fixed i)
        (Finset.mem_powerset.mpr ((fixedX _).mp hi))
        (Finset.mem_powerset.mpr ((fixedX _).mp hj)) eq))) global
  let g (i : I) : V i ↪ Fin n := ⟨fun z ↦ w ⟨i,z⟩, fun u v eq ↦ sigma_mk_injective (localInj
    ⟨i,u⟩ ((nm ..).mpr rfl) ((nm ..).mpr rfl) eq)⟩
  have mapped (j : J) : (X j).image w = j.2.val.image (g j.1) := by
    dsimp only [X]; rw [Finset.image_image]; rfl
  refine ⟨g, fun i z hz ↦ keep ⟨i,z⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩),
    fun i z hz ↦ pool ⟨i,z⟩ (fun h ↦ hz (Finset.mem_filter.mp h).2), fun i e he h ↦
      mapped ⟨i,⟨e,he⟩⟩ ▸ host ⟨i,⟨e,he⟩⟩ (fun inc ↦ h ((fixedX _).mp inc)), ?_, ?_⟩
  · intro i j ne; apply Finset.disjoint_left.mpr; intro e hi hj
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi; obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hj
    have same := unique ((mapped ⟨i,⟨s,hs⟩⟩).trans (eq.symm.trans (mapped ⟨j,⟨b,hb⟩⟩).symm))
    exact ne (congrArg Sigma.fst same)
  · intro s hs
    have inc : (Finset.univ.biUnion fun i ↦ (F i).image (Finset.image (g i))).filter (s ⊆ ·) ⊆
        (Finset.univ.filter fun j ↦ s ⊆ (X j).image w).image (fun j ↦ (X j).image w) := by
      intro e he; obtain ⟨used,sub⟩ := Finset.mem_filter.mp he
      obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp used; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨⟨i,⟨b,hb⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mapped ⟨i,⟨b,hb⟩⟩).symm ▸ sub⟩,mapped _⟩
    apply (Finset.card_le_card inc).trans (Finset.card_image_le.trans ((load s hs.le).trans ?_))
    simpa only [hs, Nat.sub_self, pow_zero, Nat.mul_one] using limit

end MathlibExt.Combinatorics.UniversalCycles
