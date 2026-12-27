/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NoncrossingPartition.Pairing

/-!
# Original chord constraints under splitting a noncrossing perfect matching

Use the existing fixed-point-free nested involutions. The subproblems use local indices,
but admissibility and edge costs refer to global original endpoints. A forward arc is
recorded only once. The first chord, the inside matching and the outside matching account
for all such arcs, for any predicate on their original endpoints.
-/

@[expose] public section
namespace NoncrossingPartition

/-- **A predicate holds on every original chord of a local matching.** A block of `n`
consecutive vertices begins at original index `s`. Visit only the smaller endpoint of each
pair, so a constraint need not be symmetric in its arguments.

Source: the first-chord interval decomposition in M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1.2, pp.
2–3](https://arxiv.org/pdf/1602.04922v1#page=2). -/
def OnChords (s n : ℕ) (f : ℕ → ℕ) (P : ℕ → ℕ → Prop) :=
  ∀ i < n, i < f i → P (s+i) (s+f i)

/-- **Universal constraints split over the first chord.** The inner and outer matchings
are shifted to their true starting indices: the outer block starts *after* the selected
partner. The equivalence includes the two cases of an empty subinterval.

Source: interval recurrence of M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1.2, pp.
2–3](https://arxiv.org/pdf/1602.04922v1#page=2), expressed for arbitrary original-chord
predicates. -/
theorem onChords_glue (s j m : ℕ) (g h : ℕ → ℕ) (P : ℕ → ℕ → Prop) :
    OnChords s (j+m+2) (glue j m g h) P ↔ P s (s+j+1) ∧ OnChords (s+1) j g P ∧
      OnChords (s+j+2) m h P := by
  constructor
  · intro ok
    have first := ok 0 (by omega) (by rw [glue_zero]; omega)
    refine ⟨by simpa [glue_zero,Nat.add_assoc] using first,?_,?_⟩
    · intro i hi forward; have val := glue_inside (g := g) (h := h) (m := m)
        (show 1 ≤ i+1 by omega) (show i+1 ≤ j by omega)
      have result := ok (i+1) (by omega) (by rw [val]; simp [forward])
      rw [val,Nat.add_sub_cancel] at result
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using result
    · intro i hi forward; have val := glue_outside (g := g) (h := h) (show j+2 ≤ i+(j+2) by omega)
        (show i+(j+2) < j+m+2 by omega)
      have result := ok (i+(j+2)) (by omega) (by rw [val]; simp [forward])
      rw [val,Nat.add_sub_cancel] at result
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using result
  · rintro ⟨outer,inside,outside⟩ i hi forward
    rcases region i j m with rfl|⟨lo,up⟩|rfl|⟨lo,up⟩|large
    · simpa [glue_zero,Nat.add_assoc] using outer
    · rw [glue_inside lo up] at forward ⊢
      have a : i-1 < j := by omega
      have b : i-1 < g (i-1) := by omega
      convert inside (i-1) a b using 1 <;> omega
    · rw [glue_mid] at forward; omega
    · rw [glue_outside lo up] at forward ⊢
      have a : i-(j+2) < m := by omega
      have b : i-(j+2) < h (i-(j+2)) := by omega
      convert outside (i-(j+2)) a b using 1 <;> omega
    · omega

/-- **Decompose an arbitrary nonempty existing matching without changing its mate map.**
This is the competitor direction: the matching need not have been produced by a dynamic
program. Zero is paired to `j+1` and the two smaller involutions glue back to exactly `f`.

Source: first-chord split of M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2), using `NoncrossingPartition.splitEquiv`. -/
theorem IsNCMatching.factor_first {n : ℕ} {f : ℕ → ℕ} (hf : IsNCMatching n f) (pos : 0 < n) :
    ∃ j m g h, n = j+m+2 ∧ IsNCMatching j g ∧ IsNCMatching m h ∧ f = glue j m g h := by
  have lt := hf.lt 0 pos; have ne := hf.ne 0 pos
  let j := f 0-1; let m := n-f 0-1
  have at0 : f 0 = j+1 := by dsimp [j]; omega
  have len : n = j+m+2 := by dsimp [j,m]; omega
  let a : {g : NCMatching n // g.1 0 = j+1} := ⟨⟨f,hf⟩,at0⟩
  let E := splitEquiv (j := j) (m := m) len
  exact ⟨j,m,insideMatching j f,outsideMatching j m f,len,isNCMatching_insideMatching hf at0,
    isNCMatching_outsideMatching hf at0 len,congrArg (fun v => v.1.1) (E.symm_apply_apply a).symm⟩

/-- **Forward pairs of a mate map.** List `(i,f i)` for `i < n` and `i < f i`, in order of
`i`. For a perfect mate map these are the original chords, each listed once. The function
itself does not check the partner bound or whether the pairs form a matching.

Source: labeled segments of M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2). -/
def chords (n : ℕ) (f : ℕ → ℕ) :=
  ((List.range n).filter (fun i => decide (i < f i))).map (fun i => (i,f i))

/-- **Membership in the reported chord list.** Each stored pair is oriented from its
smaller to its larger endpoint. Only the first index is checked against `n`.

Source: witness convention here for M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2). -/
theorem mem_chords {n i j : ℕ} {f : ℕ → ℕ} : (i,j) ∈ chords n f ↔ i < n ∧ i < j ∧ f i = j := by
  simp [chords]; grind

/-- **Every original vertex is used by exactly one reported chord.** This asserts both
perfect coverage and uniqueness in the explicit output; orientation does not drop a pair.

Source: perfect matching definition of M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1, p.
1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
theorem IsNCMatching.unique_chord {n : ℕ} {f : ℕ → ℕ} (hf : IsNCMatching n f) {i : ℕ} (hi : i < n) :
    ∃! c : ℕ × ℕ, c ∈ chords n f ∧ (c.1 = i ∨ c.2 = i) := by
  have inv := hf.invol i hi; have lt := hf.lt i hi
  rcases lt_or_gt_of_ne (hf.ne i hi) with left|right
  · refine ⟨(f i,i),⟨mem_chords.mpr ⟨lt,left,inv⟩,.inr rfl⟩,?_⟩
    rintro ⟨a,b⟩ ⟨m,e⟩; obtain ⟨ha,ab,eq⟩ := mem_chords.mp m
    change a = i ∨ b = i at e; rcases e with rfl|rfl
    · omega
    · have := hf.invol a ha; rw [eq] at this; simp [this]
  · refine ⟨(i,f i),⟨mem_chords.mpr ⟨hi,right,rfl⟩,.inl rfl⟩,?_⟩
    rintro ⟨a,b⟩ ⟨m,e⟩; obtain ⟨ha,ab,eq⟩ := mem_chords.mp m
    change a = i ∨ b = i at e; rcases e with rfl|rfl
    · simp [eq]
    · have := hf.invol a ha; rw [eq] at this; omega


/-- **Perfect matching before imposing noncrossing.** The fixed-point-free involution
pairs the `n` original vertices and fixes out-of-range indices. This permits arbitrary
competitors, including ones whose chords cross.

Source: perfect matching definition of M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1, p.
1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
def PairsUp (n : ℕ) (f : ℕ → ℕ) := (∀ i < n, f i < n) ∧ (∀ i < n, f i ≠ i) ∧
  (∀ i < n, f (f i) = i) ∧ ∀ i, n ≤ i → f i = i

/-- **Alternating endpoints of two forward chords.** This is symmetric between the
chords and strictly interleaves all four indices; sharing an endpoint is not a crossing.

Source: separation of a convex polygon by a matching edge in M. Savić and M. Stojaković, *Faster
Bottleneck Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2, p. 2](https://arxiv.org/pdf/1602.04922v1#page=2). -/
def Alternates (a b c d : ℕ) := (a<c ∧ c<b ∧ b<d) ∨ (c<a ∧ a<d ∧ d<b)

/-- **Nesting agrees with absence of alternating pairs in an arbitrary perfect matching.**
Both possible ways to escape the first chord's interior give crossing forward chords,
using involutivity to reverse a chord pointing to the left.

Source: chord separation in M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2), related here to the existing `IsNCMatching`
mate-function representation. -/
theorem isNCMatching_iff_no_alternation (n : ℕ) (f : ℕ → ℕ) : IsNCMatching n f ↔
    PairsUp n f ∧ ∀ a < n, ∀ c < n, a < f a → c < f c → a ≠ c → ¬Alternates a (f a) c (f c) := by
  constructor
  · intro ok; refine ⟨⟨ok.lt,ok.ne,ok.invol,ok.fix⟩,?_⟩
    rintro a _ c _ _ _ _ (⟨ac,cb,bd⟩|⟨ca,ad,db⟩)
    · exact bd.asymm (ok.nested a c ac cb).2
    · exact db.asymm (ok.nested c a ca ad).2
  · rintro ⟨⟨bound,ne,inv,fix⟩,safe⟩; refine ⟨bound,ne,inv,?_,fix⟩
    intro a c ac cb
    have an : a < n := by by_contra! h; rw [fix a h] at cb; omega
    have bn := bound _ an; have cn : c < n := by omega
    have dn := bound _ cn
    have dnotA : f c ≠ a := by intro eq; have h := inv _ cn; rw [eq] at h; omega
    have dnotB : f c ≠ f a := fun eq =>
      ac.ne ((inv a an).symm.trans ((congrArg f eq.symm).trans (inv c cn)))
    constructor
    · by_contra! bad; have less : f c < a := by omega
      have h := safe (f c) dn a an (by rw [inv c cn]; omega) (by omega) less.ne
      rw [inv c cn] at h; exact h (.inl ⟨less,ac,cb⟩)
    · by_contra! bad; have more : f a < f c := by omega
      exact safe a an c cn (by omega) (by omega) ac.ne (.inl ⟨ac,cb,more⟩)

/-- **Distinct forward pairs have four distinct original endpoints.** No geometric
argument for a crossing test must handle shared endpoints in a perfect matching.

Source: perfect matching condition in M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
theorem PairsUp.distinct_ends {n : ℕ} {f : ℕ → ℕ} (h : PairsUp n f) {a c : ℕ}
    (ha : a < n) (hc : c < n) (fa : a < f a) (fc : c < f c) (ac : a ≠ c) :
    a ≠ f c ∧ f a ≠ c ∧ f a ≠ f c := by
  have ia := h.2.2.1 a ha; have ic := h.2.2.1 c hc
  constructor
  · intro eq; rw [← eq] at ic; omega
  constructor
  · intro eq; rw [eq] at ia; omega
  · exact fun eq => ac (ia.symm.trans ((congrArg f eq).trans ic))


/-- **The chord list has precisely half as many entries as the matching has vertices.**
Forward endpoints and backward endpoints are interchanged by the same involution. The
list has no repeated chords, independently of costs or how ties are broken.

Source: `n/2` segments of a perfect matching in M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1, p.
1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
theorem PairsUp.chord_count {n : ℕ} {f : ℕ → ℕ} (ok : PairsUp n f) :
    (chords n f).Nodup ∧ 2*(chords n f).length = n := by
  classical
  let L := (List.range n).filter (fun i => decide (i < f i))
  have nd : L.Nodup := List.nodup_range.filter _
  have mem (i) : i ∈ L.toFinset ↔ i < n ∧ i < f i  := by simp [L]
  have each (i) : i ∈ L.toFinset.image f ↔ i < n ∧ f i < i := by
    constructor
    · intro m; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp m; obtain ⟨an,h⟩ := (mem _).mp ha
      exact ⟨ok.1 a an,by simpa [ok.2.2.1 a an] using h⟩
    · rintro ⟨inn,lt⟩; refine Finset.mem_image.mpr ⟨f i,(mem _).mpr ⟨ok.1 i inn,?_⟩,ok.2.2.1 i inn⟩
      simpa [ok.2.2.1 i inn] using lt
  have eq : L.toFinset ∪ L.toFinset.image f = Finset.range n := by
    ext i; simp only [Finset.mem_union,mem,each,Finset.mem_range]; constructor
    · rintro (h|h) <;> exact h.1
    · intro hi; have := ok.2.1 i hi; omega
  have dis : Disjoint L.toFinset (L.toFinset.image f) := by
    apply Finset.disjoint_left.mpr; intro i ml mr; exact ((mem i).mp ml).2.asymm ((each i).mp mr).2
  have image : (L.toFinset.image f).card = L.toFinset.card := by
    apply Finset.card_image_of_injOn; intro a ma b mb h
    exact (ok.2.2.1 a ((mem a).mp ma).1).symm.trans
      ((congrArg f h).trans (ok.2.2.1 b ((mem b).mp mb).1))
  have card := congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint dis,image,List.toFinset_card_of_nodup nd,
    Finset.card_range] at card
  exact ⟨nd.map (f := fun i => (i,f i)) (fun _ _ h => congrArg Prod.fst h),by
    change 2*(L.map _).length = n; rw [List.length_map]; omega⟩

end NoncrossingPartition
