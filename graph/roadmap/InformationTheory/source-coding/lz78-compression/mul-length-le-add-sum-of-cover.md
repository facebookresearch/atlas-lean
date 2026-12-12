# Distinct words with a cover

If `ws` is a list of pairwise distinct words and every
entry shorter than `m` lies in the finite set `S`, then
`m · |ws| ≤ |ws.flatten| + ∑_{w ∈ S} max(m - |w|, 0)`.
