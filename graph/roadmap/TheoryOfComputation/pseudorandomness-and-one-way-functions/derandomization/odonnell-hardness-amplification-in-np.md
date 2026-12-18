# O'Donnell: hardness amplification within NP

O'Donnell proved hardness amplification inside NP: a balanced mildly hard NP function yields an NP function that is hard to compute on noticeably more than half of the inputs, using monotone combining functions.

**Theorem (O'Donnell, 2004).** If there is a balanced function $f \in \mathrm{NP}$ such that every circuit of size $\mathrm{poly}(n)$ disagrees with $f$ on at least a $1/\mathrm{poly}(n)$ fraction of inputs, then for every $\varepsilon > 0$ there is a function $g \in \mathrm{NP}$ such that every circuit of size $\mathrm{poly}(n)$ agrees with $g$ on at most a $1/2 + n^{-1/2 + \varepsilon}$ fraction of inputs.

## Expansion

Set $g(x_1, \dots, x_k) = C(f(x_1), \dots, f(x_k))$ for a monotone function $C$, so that $g \in \mathrm{NP}$. Using Impagliazzo's hard-core set lemma, $g$'s hardness is governed by the expected bias of $C$ under random restrictions that fix the inputs outside a hard-core set, which O'Donnell relates to the noise stability of $C$. Choosing $C$ as a composition of tribes and recursive majorities of three with low noise stability gives the stated bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Impagliazzo's hard-core set lemma.
- Noise stability of monotone Boolean functions and its relation to expected bias under random restrictions.

## Depends on

- [Yao's XOR lemma: hardness amplification by XOR](../yao-s-xor-lemma/yao-xor-lemma.md)

## Proof depends on

- [Yao's XOR lemma: hardness amplification by XOR](../yao-s-xor-lemma/yao-xor-lemma.md)

## Sources

- R. O'Donnell, "Hardness amplification within NP", Journal of Computer and System Sciences 69(1) (2004), 68–94, [doi:10.1016/j.jcss.2004.01.001](https://doi.org/10.1016/j.jcss.2004.01.001) (main theorem, stated in the abstract and Section 1).
