# Qudit Pauli operators over a finite field

Let $q = p^m$ be a prime power, $\mathbb{F}_q$ the field with $q$ elements, $\operatorname{tr} : \mathbb{F}_q \to \mathbb{F}_p$
the field trace and $\omega = e^{2\pi i / p}$. On $\mathbb{C}^q$ with basis $|x\rangle$, $x \in \mathbb{F}_q$, define

$$X(a) |x\rangle = |x + a\rangle, \qquad Z(b) |x\rangle = \omega^{\operatorname{tr}(b x)} |x\rangle \qquad (a, b \in \mathbb{F}_q),$$

and on $(\mathbb{C}^q)^{\otimes n}$ let $X(\mathbf a) Z(\mathbf b) = X(a_1) Z(b_1) \otimes \cdots \otimes X(a_n) Z(b_n)$ for
$\mathbf a, \mathbf b \in \mathbb{F}_q^n$. The error group $G_n$ consists of the $\omega^c X(\mathbf a) Z(\mathbf b)$ with $c \in \mathbb{F}_p$.

## Remarks

The source's claims beyond the statement above. Ketkar, Klappenecker, Kumar and Sarvepalli write that the set $E = \{X(a)Z(b) \mid a, b \in \mathbb{F}_q\}$ "has some interesting properties, namely (a) it contains the identity matrix, (b) the product of two matrices in $E$ is a scalar multiple of another element in $E$, and (c) the trace $\operatorname{Tr}(A^\dagger B) = 0$ for distinct elements $A, B$ of $E$. A finite set of $q^2$ unitary matrices that satisfy the properties (a), (b), and (c) is called a nice error basis", that "The set $E$ of error operators forms a basis of the set of complex $q \times q$ matrices thanks to property (c)" (Section 2, "Stabilizer Codes", paragraph "Error Bases", of arXiv:quant-ph/0508070; Section II of the journal version), that "The set $E_n = \{X(\mathbf a)Z(\mathbf b) \mid \mathbf a, \mathbf b \in \mathbb{F}_q^n\}$ is a nice error basis on the complex vector space $\mathbb{C}^{q^n}$" (Corollary 4), and that "the elements $E$ and $E'$ commute if and only if the trace symplectic form $\operatorname{tr}(\mathbf b \cdot \mathbf a' - \mathbf b' \cdot \mathbf a)$ vanishes" (Lemma 5). These are [Qudit Pauli operators form a nice error basis](qudit-pauli-nice-error-basis.md) and [Commutation in the qudit error group](qudit-pauli-commute-iff.md).

## Depends on

- [The Pauli group on $n$ qubits](pauli-group-on-n-qubits.md)

## Expansion

For $q = 2$ these are the qubit Pauli operators $X^a Z^b$ up to phase. When $p = 2$ the phases $\omega^c = \pm 1$ do not suffice to build stabilizers: for $n = 1$ and $q = 2$ the vector $(1, 1)$ lifts only to $\pm XZ$, which square to $-I$. Stabilizer codes in characteristic $2$ therefore use the extension $\tilde G_n$ of $G_n$ by the phases $i^c$, which contains $iXZ = Y$; this extension is a convention of this page, not part of Ketkar et al.'s definition of $G_n$ (derived, not stated in the source).

## Sources

- A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070, Section II (Section 2 of the arXiv copy), the definitions of $X(a)$ and $Z(b)$, Lemma 1, Corollary 4 and Lemma 5.
