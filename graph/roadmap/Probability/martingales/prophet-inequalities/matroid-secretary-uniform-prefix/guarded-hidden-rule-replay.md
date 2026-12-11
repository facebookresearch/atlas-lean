# Guarded replay of the hidden-vector rule

Fix $n\ge 0$ and a [hidden-vector rule](../hidden-rule.md) $A$ with bit-string seeds and observation mask $J(r)$ for seed $r$. Let $Q$ be a finite set of secretary seeds with the discrete measurable structure. Fix a length map $K:Q\to\{0,\ldots,n\}$ and a decoder $d(q,P)$ from a seed and a subset of labels to a hidden-rule seed.

The replay rule rejects the first $K(q)$ arrivals. At each subsequent arrival it has observed the label set $P$ of that training prefix, decodes $r=d(q,P)$, and rejects if $J(r)\ne P$. If the two sets agree, the decision is the hidden core's decision with seed $r$, with the weights from the training prefix (zero outside $P$) as side information, and with the actual labelled arrival history through the current label as its prefix. No future arrival is supplied to the core.

For every $q$, every real weight vector $w$, every permutation $\pi$, and every time $t\ge 0$, let $P$ be the set of the first $K(q)$ labels of $\pi$ and let $r=d(q,P)$. The accepted set of the replay rule after $t$ arrivals is the hidden rule's accepted set after $t$ arrivals on $(r,w,\pi)$ if $J(r)=P$, and is empty if $J(r)\ne P$. This compares accepted sets at every prefix, even at a seed of probability zero.

## Depends on

- [Hidden rule](../hidden-rule.md)
- [Observed weight vector](../observed.md)
- [Hidden accepted set through a prefix](../accepted-through-2.md)
- [Secretary rule](../secretary-rule.md)
- [Secretary accepted set through a prefix](../accepted-through-3.md)

## Proof depends on

- [Forcing the secretary rule to reject its training prefix](../to-prefix-rule-2.md)

## Expansion

State the agreement of the two inclusive histories and side-information vectors after training (`decoder_history` and the prefix-label and prefix-weight lemmas it uses). Keep both the matching and mismatching cases of the decoder guard, not just the almost-sure matching case.

## Sources

- OpenAI, [`OAI.MatroidProphet.SecretaryReplay.reconstructedRule`, `reconstructed_acceptedThrough`, and `reconstructed_acceptedThrough_of_mismatch`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Secretary/ReplayRule.lean#L20-L104), at commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`; [MatroidSecretary kernel receipt](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/MatroidSecretary.json), 10 October 2026.
