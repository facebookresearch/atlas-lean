# The theory of binary strings with regular, length and string-to-number constraints

The theory $T^{\mathrm{RE}}_{\mathrm{ln}}$ is the first-order theory of a two-sorted structure of binary strings and natural numbers with constants for strings, regular-language membership, the length of a string and the value of a string read as a binary numeral, without string concatenation.

Let $\Sigma = \{0, 1\}$. For $u = u_{n-1} \cdots u_0 \in \Sigma^*$ let $[\![u]\!] = \sum_{i=0}^{n-1} 2^i u_i$ be its value as a binary numeral, most significant digit first, leading zeros allowed, and $0$ for the empty word. The structure is

$$
\langle \Sigma^*, \mathbb{N};\ \{w\}_{w \in \Sigma^*},\ \mathrm{len},\ \mathrm{sn},\ \{R_i\}_{i \in \mathbb{N}},\ 0, 1, + \rangle,
$$

where $\{w\}_{w \in \Sigma^*}$ are the string constants, $\mathrm{len} : \Sigma^* \to \mathbb{N}$ returns $\mathrm{len}(w) = |w|$, $\mathrm{sn} : \Sigma^* \to \mathbb{N}$ returns $\mathrm{sn}(u) = [\![u]\!]$, $R_0, R_1, \dots \subseteq \Sigma^*$ enumerate all regular languages, and the remaining predicates, constants and functions have their standard meaning. It is the structure of the theory $T_{\mathrm{lnc}}$ with the string concatenation operator removed.

*Formulas and size.* The existential fragment consists of the sentences $\exists \boldsymbol{x}\, \varphi$ with $\varphi$ a quantifier-free formula of the signature of this structure, with string constants, string and integer variables, integer terms built with $\mathrm{len}$, $\mathrm{sn}$, $0$, $1$ and $+$, and the predicates $R_i$. For the translation to generalised Semënov arithmetic the source reads the structure relationally, with $\mathrm{len}(s, x)$ and $\mathrm{sn}(s, x)$ the relations $|s| = x$ and $[\![s]\!] = x$ between a string variable $s$ and an integer variable $x$, and considers the atomic formulas

- $R(s)$ for a string variable $s$ and a regular language $R$;
- $s = t$ for string variables $s, t$;
- $\mathrm{len}(s, x)$ and $\mathrm{sn}(s, x)$ for a string variable $s$ and an integer variable $x$;
- $\boldsymbol{a} \cdot \boldsymbol{x} \ge b$ for a vector $\boldsymbol{a}$ of integers, an integer $b$ and a vector $\boldsymbol{x}$ of integer variables, which range over $\mathbb{N}$.

The size of a formula is the number of symbols needed to write it down, with numbers in binary, where the size of $R$ is the size of the smallest deterministic finite automaton accepting $R$.

*Where this differs from the usual string theories.* Strings are binary words only; the value $\mathrm{sn}(u)$ reads every word, leading zeros included, as a numeral, so different words can have the same value; and there is no concatenation.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Draghici, Haase and Manea write: "Complementing the practical results of [4], [3] showed a series of theoretical results regarding fragments of $T_{\mathrm{lnc}}$. In particular, the existential theory of $T_{\mathrm{lnc}}$ is shown to be undecidable." (Section 6), and "Moreover, [3] leaves as an open problem the question whether the existential theories of $T^{\mathrm{RE}}_{\mathrm{ln}}$ and $T^{\mathrm{RE}}_{\mathrm{nc}}$, which drop the concatenation operator and length function, respectively, are decidable." (Section 6). The source cites a published journal article for the first claim and does not reprove it.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 2.2 (the value $[\![u]\!]$), Section 6 (the structure of $T_{\mathrm{lnc}}$ and the theory $T^{\mathrm{RE}}_{\mathrm{ln}}$) and Appendix A.4 (the relational reading, the atomic formulas and the size of a formula).
