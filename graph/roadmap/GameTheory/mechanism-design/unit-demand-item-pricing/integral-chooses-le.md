# One item of the copies bound

For arbitrary real prices `q`, the expected payment for
item `i` is at most the expected virtual valuation of copy `i` when it wins the copies auction.
Conditioning on the other values `w`, the buyer takes item `i` when `vᵢ` exceeds the threshold
`t = qᵢ + max(0, maxⱼ≠ᵢ (wⱼ - qⱼ)) ≥ qᵢ` (up to the null tie `vᵢ = t`), and
`t · P(vᵢ > t) ≤ E[φᵢ 1{vᵢ > t}]` (CHK 2008, proof of Lemma 5).
