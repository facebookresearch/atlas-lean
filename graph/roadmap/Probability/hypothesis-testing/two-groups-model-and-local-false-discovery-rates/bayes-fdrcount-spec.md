# The largest call set with controlled posterior expected FDR

Let the calls be indexed in
decreasing order of their posterior probabilities `p` (`Antitone p`; ties in any order), let
`γ ≥ 0`, and let `k = bayesFDRCount p γ`, the length of the longest prefix whose posterior expected
false discovery rate is at most `γ`. Then

1. the first `k` calls have posterior expected FDR at most `γ`;
2. every call set `R` with posterior expected FDR at most `γ` has at most `k` calls;
3. every prefix of length `j ≤ k` has posterior expected FDR at most `γ`, and every prefix of
   length `k < j ≤ m` exceeds `γ`, so summing `1 - p i` in this order and stopping before the
   running mean first exceeds `γ` selects the same `k` calls.

## Sources

- J. Köster, L. J. Dijkstra, T. Marschall, A. Schönhuth, *Varlociraptor: enhancing sensitivity and controlling false discovery rate in somatic indel discovery*, Genome Biology 21 (2020), 98, section "False discovery rate control" (the largest call set with expected FDR at most `γ`, obtained by sorting the calls by `1 - p i` in ascending order).
