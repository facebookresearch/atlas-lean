# Binary coding of a semi-Thue system preserves termination

Let $T = (\Sigma, R)$ be a semi-Thue system over $\Sigma = \{a_1, \dots, a_k\}$, let
$\varphi : \Sigma^* \to \{a, b\}^*$ be the coding given on letters by $\varphi(a_i) = a b^i a$, and let

$$R' = \{(\varphi(x), \varphi(y)) \mid (x, y) \in R\}, \qquad T' = (\{a, b\}, R') .$$

**Lemma (Claus's coding).** For all words $w, w' \in \Sigma^*$ one has $w \to_T w'$ if and only if
$\varphi(w) \to_{T'} \varphi(w')$. Hence $T$ [terminates on](termination-of-a-semi-thue-system.md) a word $w$
if and only if $T'$ terminates on $\varphi(w)$, so the termination problem of $T$ reduces to the termination
problem of $T'$.

The system $T'$ has as many rules as $T$; both sides of each of its rules lie in $(abb^*a)^*$, and a side of a
rule of $T'$ is empty exactly when the corresponding side of the rule of $T$ is, so $T'$ has
[nonempty sides](nonempty-rules.md) exactly when $T$ has. The source calls the equivalence immediate: every
occurrence of $\varphi(x)$ in $\varphi(w)$ begins at a block boundary, because each block $ab^ia$ has $i \ge 1$.

## Depends on

- [One-step rewriting](step.md)
- [Termination of a semi-Thue system on a word](termination-of-a-semi-thue-system.md)
- [Rewriting systems with nonempty sides](nonempty-rules.md)

## Proof depends on

None.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Section 3, p. 553, which defines the coding $\varphi$, states "It is immediate that $w \to_T w'$ in $T$ if and only if $\varphi(w) \to_{T'} \varphi(w')$ in $T'$" and concludes "It follows that if $T$ has undecidable (individual) word problem or termination problem, then so does the semi-Thue system $T'$", and records that the encoded rules have their sides in $(abb^*a)^*$. Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
- V. Claus, "Some remarks on PCP(k) and related problems", *Bulletin of the EATCS* 12 (1980), 54–61, the origin of the construction, as the paper above cites it (not read here).
