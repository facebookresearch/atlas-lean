/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PathAbsorber
public import MathlibExt.Combinatorics.UniversalCycles.Rooted

/-!
# One rooted absorber for all terminal link leftovers
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/- **One path absorber for all divisible terminal leftovers.** Fix $1\le r\le q$ and a
finite terminal vertex set $D$ in an infinite alphabet. There is a single finite family $T$
with no edge entirely in $D$ such that $T$ alone and $T$ together with any family of
$r$-subsets of $D$ of size divisible by $q$ partition into simple tight paths of $q$ edges.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (reserving all terminal absorbers;
tight-path construction derived here)][glockKuhnLoOsthus2023]. -/
private theorem universal_path_absorber {V : Type*} [Infinite V] [DecidableEq V] {r q : ℕ}
    (hr : 0 < r) (hrq : r ≤ q) (D : Finset V) : ∃ A : Finset (Finset V),
    (∀ e ∈ A, ∃ v ∈ e, v ∉ D) ∧ HasPathPartition r q A ∧
      ∀ H ⊆ D.powersetCard r, q ∣ H.card → HasPathPartition r q (A ∪ H) := by
  classical
  let K := D.powersetCard r
  let L := K.powerset.filter fun H ↦ q ∣ H.card
  have build (F : Finset (Finset (Finset V))) (hf : F ⊆ L) : ∃ A : Finset (Finset V),
      (∀ e ∈ A, ∃ v ∈ e, v ∉ D) ∧ HasPathPartition r q A ∧
      ∀ H ∈ F, HasPathPartition r q (A ∪ H) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨∅, by simp, ⟨∅, by simp, by simp⟩, by simp⟩
    | insert H F _ ih =>
      obtain ⟨A, ha, hp, hall⟩ := ih (fun e he ↦ hf (Finset.mem_insert_of_mem he))
      have hL := hf (Finset.mem_insert_self H F)
      have hK := Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1
      let O := D ∪ A.biUnion id
      obtain ⟨T, ht, _, h₁, h₂⟩ := path_divisible_absorber hr hrq H (Finset.mem_filter.mp hL).2
        (fun e he ↦ (Finset.mem_powersetCard.mp (hK he)).2) O
      have dt : Disjoint A T := Finset.disjoint_left.mpr fun e hA hT ↦ by
        obtain ⟨v, hv, hn⟩ := ht e hT
        exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hA, hv⟩))
      have dh (Z : Finset (Finset V)) (hz : Z ⊆ K) (B : Finset (Finset V))
          (hB : ∀ e ∈ B, ∃ v ∈ e, v ∉ D) : Disjoint B Z := Finset.disjoint_left.mpr fun e h h' ↦ by
        obtain ⟨v, hv, hn⟩ := hB e h
        exact hn ((Finset.mem_powersetCard.mp (hz h')).1 hv)
      have fresh (e : Finset V) (he : e ∈ T) : ∃ v ∈ e, v ∉ D := by
        obtain ⟨v, hv, hn⟩ := ht e he
        exact ⟨v, hv, fun h ↦ hn (Finset.mem_union_left _ h)⟩
      refine ⟨A ∪ T, fun e he ↦ (Finset.mem_union.mp he).elim (ha e) (fresh e),
        path_partition_pair hp h₁ dt, ?_⟩
      intro Z hZ
      rcases Finset.mem_insert.mp hZ with rfl | hZ
      · rw [Finset.union_assoc]
        exact path_partition_pair hp h₂ (Finset.disjoint_union_right.mpr ⟨dt, dh _ hK _ ha⟩)
      · have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp
          (hf (Finset.mem_insert_of_mem hZ))).1
        rw [Finset.union_right_comm]
        exact path_partition_pair (hall Z hZ) h₁
          (Finset.disjoint_union_left.mpr ⟨dt, (dh _ hsub _ fresh).symm⟩)
  obtain ⟨A, ha, hp, h⟩ := build L Finset.Subset.rfl
  exact ⟨A, ha, hp, fun H hH hdiv ↦ h H (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH, hdiv⟩)⟩

private theorem uniform {V : Type*} [DecidableEq V] {r q : ℕ} {A : Finset (Finset V)}
    (h : HasPathPartition r q A) : ∀ e ∈ A, e.card = r := by
  obtain ⟨C, _, rfl⟩ := h
  intro e he
  obtain ⟨f, _, hmem⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
  rw [Finset.card_image_of_injective _ (fun a b eq ↦ Fin.ext (by
    have hh := congrArg Fin.val (f.injective eq)
    change i.val + a.val = i.val + b.val at hh
    omega))]
  simp

private theorem transfer {V W : Type*} [DecidableEq V] [DecidableEq W] {r q : ℕ}
    (hr : 0 < r) (hq : 0 < q) (A : Finset (Finset V)) (D : Finset V) (f : V → W)
    (hf : Set.InjOn f D) (hD : ∀ e ∈ A, e ⊆ D) (hp : HasPathPartition r q A) :
    HasPathPartition r q (A.image (Finset.image f)) := by
  classical
  obtain ⟨C, hC, rfl⟩ := hp
  have sub (g : ↥C) {s : Finset V} (hs : s ∈ pathCopy r q g.val) : s ⊆ D :=
    hD _ (Finset.mem_biUnion.mpr ⟨g.val, g.property, hs⟩)
  have inside (g : ↥C) (a : Fin (r + q - 1)) : g.val a ∈ D := by
    let i : Fin q := ⟨min a.val (q - 1), by omega⟩
    let j : Fin r := ⟨a.val - i.val, by dsimp [i]; have hh := a.isLt; omega⟩
    have he : i.val + j.val = a.val := by dsimp [i, j]; omega
    have hs := sub g (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    apply hs
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, congrArg g.val (Fin.ext he)⟩
  let push (g : ↥C) : Fin (r + q - 1) ↪ W := ⟨fun i ↦ f (g.val i),
    fun i j he ↦ g.val.injective (hf (inside g i) (inside g j) he)⟩
  have he (g : ↥C) : pathCopy r q (push g) = (pathCopy r q g.val).image (Finset.image f) := by
    simp only [pathCopy, Finset.image_image, Function.comp_def]
    rfl
  refine ⟨Finset.univ.image push, ?_, ?_⟩
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    change Disjoint (pathCopy r q (push i)) (pathCopy r q (push j))
    rw [he, he]
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨a, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hba, eq⟩ := Finset.mem_image.mp ht
    have h₁ := Finset.image_injOn_powerset_of_injOn hf (Finset.mem_powerset.mpr (sub j hba))
      (Finset.mem_powerset.mpr (sub i hab)) eq
    exact Finset.disjoint_left.mp (hC i.property j.property
      (fun h ↦ hne (congrArg push (Subtype.ext h)))) hab (h₁ ▸ hba)
  · ext s
    simp only [Finset.image_biUnion, Finset.biUnion_image, Finset.mem_biUnion, Finset.mem_univ,
      true_and, he, Finset.mem_image]
    exact ⟨fun ⟨i, a, ha, h⟩ ↦ ⟨i, i.property, a, ha, h⟩,
      fun ⟨i, hi, a, ha, h⟩ ↦ ⟨⟨i, hi⟩, a, ha, h⟩⟩

/-- **A universal link absorber with confined support.** Fix $1\le r\le q$ and a
terminal size $m$. There is a constant $h$ such that the following holds on any nonempty
finite alphabet. Fix $m$ terminal vertices $D$ and a disjoint pool $U$. Suppose that
$|U|\ge h+bh$ and every family $T$ of at most $h$ sets of size $r-1$ has at least
$|U|-b|T|$ common extending vertices in $U$ for a host $G$. Then $G$ contains one family
$A$ of at most $h$ edges, supported on $D\cup U$ with no edge entirely in $D$. Both $A$
and $A\cup H$ partition into
tight paths of $q$ edges for every family $H$ of $r$-subsets of $D$ with $q\mid |H|$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted absorber placement; link specialization)][glockKuhnLoOsthus2023]. -/
public theorem plant_terminal_path_absorber_on_support (r q m : ℕ) (hr : 0 < r) (hrq : r ≤ q) :
    ∃ h : ℕ, ∀ n b : ℕ, 0 < n → ∀ D U : Finset (Fin n), D.card = m → Disjoint U D →
      ∀ G : Finset (Finset (Fin n)), h + b * h ≤ U.card →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ h → (∀ s ∈ T, s.card = r - 1) →
        U.card - b * T.card ≤ (U.filter fun x ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∈ G).card) →
      ∃ A ⊆ G, A.card ≤ h ∧ (∀ e ∈ A, e ⊆ D ∪ U ∧ ¬e ⊆ D) ∧ HasPathPartition r q A ∧
        ∀ H ⊆ D.powersetCard r, q ∣ H.card → HasPathPartition r q (A ∪ H) := by
  classical
  let R := Finset.range m
  obtain ⟨A, hnew, hA, hAbs⟩ := universal_path_absorber hr hrq R
  let S := insert 0 (R ∪ A.biUnion id)
  let h := max S.card A.card
  have hRS : R ⊆ S := fun t ht ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)
  have hAS {e : Finset ℕ} (he : e ∈ A) : e ⊆ S := fun x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hx⟩))
  let inc (x : ℕ) : ↥S := if hx : x ∈ S then ⟨x, hx⟩ else ⟨0, Finset.mem_insert_self _ _⟩
  have val (x : ℕ) (hx : x ∈ S) : (inc x).val = x := by simp [inc, hx]
  have hinj : Set.InjOn inc S := fun x hx y hy he ↦ (val x hx).symm.trans
    ((congrArg Subtype.val he).trans (val y hy))
  let F := A.image (Finset.image inc)
  let roots := R.image inc
  have rootmem (x : ℕ) (hx : x ∈ S) : inc x ∈ roots ↔ x ∈ R := by
    constructor
    · intro ha
      obtain ⟨y, hy, eq⟩ := Finset.mem_image.mp ha
      exact hinj (hRS hy) hx eq ▸ hy
    · exact Finset.mem_image_of_mem _
  refine ⟨h, ?_⟩
  intro n b hn D U hD dis G hroom hg
  let idx := Finset.equivOfCardEq (show R.card = D.card by simp [R, hD])
  let f (x : ↥S) : Fin n := if hx : x.val ∈ R then (idx ⟨x.val, hx⟩).val else ⟨0, hn⟩
  have on (x : ℕ) (hx : x ∈ R) : f (inc x) = (idx ⟨x, hx⟩).val := by simp [f, val x (hRS hx), hx]
  have fir : Set.InjOn f roots := by
    intro a ha b hb he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    rw [on x hx, on y hy] at he
    exact congrArg inc (congrArg Subtype.val (idx.injective (Subtype.ext he)))
  have cross (e : Finset ℕ) (he : e ∈ A) : ¬e.image inc ⊆ roots := by
    obtain ⟨x, hx, hn⟩ := hnew e he
    exact fun hs ↦ hn ((rootmem x (hAS he hx)).mp (hs (Finset.mem_image_of_mem _ hx)))
  obtain ⟨g, agree, into, host⟩ := exists_rooted_embedding F G U roots f fir (fun e he h ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    exact (cross t ht h).elim) (fun e he ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.card_image_of_injOn (hinj.mono (hAS ht))).trans (uniform hA _ ht))
    (h := h) (b := b) (fun y ↦ (Finset.card_filter_le ..).trans
      (Finset.card_image_le.trans (le_max_right ..)))
    (by rw [Fintype.card_coe]; exact (Nat.add_le_add_right (le_max_left ..) _).trans hroom) hg
  let w := g ∘ inc
  have wi : Set.InjOn w S := fun _ ha _ hb he ↦ hinj ha hb (g.injective he)
  have wr (x : ℕ) (hx : x ∈ R) : w x = (idx ⟨x, hx⟩).val :=
    (agree _ (Finset.mem_image_of_mem _ hx)).trans (on x hx)
  let target := A.image (Finset.image w)
  refine ⟨target, ?_, Finset.card_image_le.trans (le_max_right ..), ?_,
    transfer hr (hr.trans_le hrq) A S w wi (fun _ he ↦ hAS he) hA, ?_⟩
  · intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    simpa only [Finset.image_image, w] using host _ (Finset.mem_image_of_mem _ hs)
  · intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    constructor
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      by_cases h : x ∈ R
      · exact Finset.mem_union_left _ ((wr x h).symm ▸ (idx ⟨x, h⟩).property)
      · exact Finset.mem_union_right _ (into (inc x) (fun h' ↦ h ((rootmem x (hAS hs hx)).mp h')))
    · obtain ⟨x, hx, hn⟩ := hnew s hs
      have outside := into (inc x) (fun h ↦ hn ((rootmem x (hAS hs hx)).mp h))
      exact fun h ↦ Finset.disjoint_left.mp dis outside (h (Finset.mem_image_of_mem w hx))
  · intro H hH hd
    let back (v : Fin n) := if hv : v ∈ D then (idx.symm ⟨v, hv⟩).val else 0
    have bin (v : Fin n) (hv : v ∈ D) : back v ∈ R := by
      simpa only [back, hv, ↓reduceDIte] using (idx.symm ⟨v, hv⟩).property
    have wb (v : Fin n) (hv : v ∈ D) : w (back v) = v := by
      rw [wr _ (bin v hv)]
      simp [back, hv]
    have bi : Set.InjOn back D := fun x hx y hy eq ↦ (wb x hx).symm.trans
      ((congrArg w eq).trans (wb y hy))
    let H' := H.image (Finset.image back)
    have mapH : H' ⊆ R.powersetCard r := by
      intro e he
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨ht, hc⟩ := Finset.mem_powersetCard.mp (hH hs)
      exact Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx; exact bin v (ht hv),
        (Finset.card_image_of_injOn (bi.mono ht)).trans hc⟩
    have card : H'.card = H.card := Finset.card_image_of_injOn
      ((Finset.image_injOn_powerset_of_injOn bi).mono (fun e he ↦ Finset.mem_powerset.mpr
        (Finset.mem_powersetCard.mp (hH he)).1))
    have ret : H'.image (Finset.image w) = H := by
      dsimp only [H']; rw [Finset.image_image]
      have eq (s : Finset (Fin n)) (hs : s ∈ H) : (s.image back).image w = s := by
        rw [Finset.image_image]
        calc _ = s.image id := Finset.image_congr fun v hv ↦
               wb v ((Finset.mem_powersetCard.mp (hH hs)).1 hv)
             _ = s := Finset.image_id
      calc _ = H.image id := Finset.image_congr eq
           _ = H := Finset.image_id
    have h := transfer hr (hr.trans_le hrq) (A ∪ H') S w wi (fun e he ↦
      (Finset.mem_union.mp he).elim (hAS ·)
        (fun h ↦ (Finset.mem_powersetCard.mp (mapH h)).1.trans hRS))
      (hAbs H' mapH (card ▸ hd))
    simpa only [Finset.image_union, ret, target] using h

end MathlibExt.Combinatorics.UniversalCycles
