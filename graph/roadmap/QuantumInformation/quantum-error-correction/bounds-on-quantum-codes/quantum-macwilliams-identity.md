# The quantum MacWilliams identity

Let $\mathcal{E}_d$ be the set of $n$-qubit Pauli products $\sigma_1 \otimes \cdots \otimes \sigma_n$,
$\sigma_j \in \{I, X, Y, Z\}$, with exactly $d$ non-identity factors. Let $O_1, O_2$ be operators on $n$ qubits (complex
$2^n \times 2^n$ matrices) with $\operatorname{Tr} O_1 \ne 0$, $\operatorname{Tr} O_2 \ne 0$ and
$\operatorname{Tr}(O_1 O_2) \ne 0$, put

$$A_d = \frac{1}{\operatorname{Tr} O_1 \operatorname{Tr} O_2} \sum_{E \in \mathcal{E}_d} \operatorname{Tr}(E O_1) \operatorname{Tr}(E^{*} O_2), \qquad
B_d = \frac{1}{\operatorname{Tr}(O_1 O_2)} \sum_{E \in \mathcal{E}_d} \operatorname{Tr}(E O_1 E^{*} O_2),$$

and let $A(x, y) = \sum_{d=0}^n A_d x^{n-d} y^d$ and $B(x, y) = \sum_{d=0}^n B_d x^{n-d} y^d$ be the homogeneous
[Shor–Laflamme $A$](shor-laflamme-a.md) and [Shor–Laflamme $B$](shor-laflamme-b.md) enumerators. Then for all
$x, y \in \mathbb{C}$

$$2^n \operatorname{Tr}(O_1 O_2)\, B(x, y) = \operatorname{Tr} O_1 \operatorname{Tr} O_2\, A(x + 3y, x - y).$$

## Remarks

The source's claims beyond the statement above. Shor and Laflamme state the identity for single-variable enumerators: "We define the weight enumerator as $A(z) = \sum_{d=0}^n A_d z^d$ (5) and a similar equation for $B$. The MacWilliams identities are relationships between the weight enumerators $A(z)$ and $B(z)$ given by $B(z) = \frac{\operatorname{tr} \mathcal{O}_1 \operatorname{tr} \mathcal{O}_2}{2^n \operatorname{tr} \mathcal{O}_1 \mathcal{O}_2} (1 + 3z)^n A\big(\frac{1 - z}{1 + 3z}\big)$ (6)" (p. 1). They note "[These are MacWilliams identities for codes over for GF(4)]" (p. 2). For $O_1 = O_2 = \mathcal{P}_c$, "a projection operator defining a quantum code", they write: "From the Cauchy-Schwartz inequality we deduce that these are non-negative numbers with $B_d \ge A_d$" (p. 2). With linear programming they draw conclusions about codes: "For example we will show that there is no degenerate 5 bit code which encodes 1 qubit of information and corrects for a general 1 bit error; this implies that the perfect code of [8,10] is the best that can attained in this respect. We will also show that there is no 9-bit code which encodes 1 qubit of information and corrects for a general 2 qubit error." (p. 1).

## Related topics

- [MacWilliams identity](../../../InformationTheory/error-correcting-codes/macwilliams-identity.md): the classical identity

## Sources

- P. Shor and R. Laflamme, *Quantum analog of the MacWilliams identities for classical coding theory*, Phys. Rev. Lett. 78 (1997), 1600–1602, read in arXiv:quant-ph/9610040v1, <https://arxiv.org/abs/quant-ph/9610040v1>: equations (1) and (3)–(6) (the sets $\mathcal{E}_d$, the weights $A_d$, $B_d$, the weight enumerator and the identity), equations (7)–(9) and (14) (the proof), and pp. 2–3 (the projector case and the codes ruled out).
