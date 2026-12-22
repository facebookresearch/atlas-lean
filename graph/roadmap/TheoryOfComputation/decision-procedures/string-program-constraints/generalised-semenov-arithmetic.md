# Generalised Semënov arithmetic

Generalised Semënov arithmetic extends the first-order theory of the natural numbers with $0$, $1$, addition and the power relation $\{(a, 2^a)\}$ by a predicate for every regular language of synchronized tuples of binary numerals, to be used without negation.

Let $\Sigma = \{0, 1\}$ and $k \ge 1$. A word $u = u_n u_{n-1} \cdots u_0 \in (\Sigma^k)^*$, with letters $u_i \in \{0, 1\}^k$, denotes the tuple

$$
[\![u]\!] = \sum_{i=0}^{n} 2^i u_i \in \mathbb{N}^k,
$$

with the most significant digit first and leading zeros allowed; for the empty word it is the empty sum, the zero tuple. For a set $L$ of words, $[\![L]\!] = \{[\![u]\!] : u \in L\}$. Write $\mathbf{0}$ for the all-zero letter of $\Sigma^k$; a language $L \subseteq (\Sigma^k)^*$ is *zero closed* if $L = \mathbf{0}^* \cdot L$.

*Semënov arithmetic* is the first-order theory of $\langle \mathbb{N}, 0, 1, +, 2^{(\cdot)} \rangle$ read as a relational structure: $+$ is the ternary addition relation and $2^{(\cdot)}$ is the binary relation $\{(a, b) \in \mathbb{N}^2 : b = 2^a\}$. Its atomic formulas are taken to be the linear equations $a_1 x_1 + \cdots + a_d x_d = b$ with $a_i, b \in \mathbb{Z}$ and the exponential equations $x = 2^y$, for variables $x_1, \dots, x_d, x, y$ ranging over $\mathbb{N}$. *Generalised Semënov arithmetic* has in addition, for every $k \ge 1$ and every regular language $L \subseteq (\Sigma^k)^*$, an atomic formula $R(x_1, \dots, x_k)$ with $R = \mathbf{0}^* \cdot L$, interpreted as the relation $[\![R]\!] \subseteq \mathbb{N}^k$. These regular atoms are used only without negation.

Its *existential fragment* consists of the formulas $\exists \boldsymbol{x}\, \Phi$ with $\Phi$ built from atomic formulas by conjunction, disjunction and negation, in which no regular atom is negated. For a formula $\Phi(x_1, \dots, x_n)$, $[\![\Phi]\!] \subseteq \mathbb{N}^n$ is the set of its satisfying assignments.

*Size.* The size of a regular atom $R(x_1, \dots, x_k)$ is the number of states of the canonical minimal deterministic finite automaton defining $R$. The size $|\varphi|$ of every other atomic formula $\varphi$ is the number of symbols needed to write it down, with numbers in binary. The size $|\Phi|$ of an existential formula $\Phi$ is the sum of the sizes of its atomic formulas.

*Where this differs from the usual definitions.* Semënov arithmetic is usually presented with the function $n \mapsto 2^n$; here it is the power relation. The regular atoms are interpreted through the values of the words of $\mathbf{0}^* L$, not as sets of words, and they carry no negation. The size of a regular atom counts only the states of its minimal automaton, not its transitions or alphabet.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Draghici, Haase and Manea write: "The full first-order theory of generalised Semënov arithmetic is known to be undecidable [11]." (Section 2.3), where their reference [11] is an unpublished manuscript. They also write: "Moreover, since we are interpreting numbers over non-negative integers, we can define the order relation in existential Semënov arithmetic. This enables us to without loss of generality assume that existential formulas of Semënov arithmetic are positive, since $\neg(x = y) \equiv x < y \vee y < x$ and $\neg(x = 2^y) \equiv \exists z\; z = 2^y \wedge \neg(x = z)$." (Section 2.3). The first claim rests on an unpublished manuscript, and the source justifies the second only by the displayed equivalences.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 1 (the structure and the regular predicates), Section 2.2 (the value $[\![u]\!]$), and Section 2.3 (Semënov arithmetic, atomic formulas, regular atoms, zero-closed languages, sizes).
