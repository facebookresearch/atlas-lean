# Termination of a semi-Thue system on a word

A semi-Thue system terminates on a word when every derivation that starts from that word is finite.

Let $T = (\Sigma, R)$ be a semi-Thue system: a finite alphabet $\Sigma$ and a finite set $R \subseteq \Sigma^* \times \Sigma^*$ of rules. Write $u \to_T v$ when $u$ rewrites to $v$ in [one step](step.md) of $R$, that is, when $u = u_1 x u_2$ and $v = u_1 y u_2$ for some rule $(x, y) \in R$ and some words $u_1, u_2 \in \Sigma^*$. The system $T$ *terminates on* a word $w \in \Sigma^*$ when there is no infinite sequence of words $w_0, w_1, w_2, \dots$ with $w_0 = w$ and $w_i \to_T w_{i+1}$ for every $i \ge 0$. The *termination problem* of $T$ asks, for an input word $w \in \Sigma^*$, whether $T$ terminates on $w$.

## Remarks

Halava and Harju (§2, p. 553) require every derivation from $w_0$ to be finite. In their general decision problem the input includes both the system and the word. Here the system is fixed, as in their Theorem 1, so only $w_0$ varies.

## Depends on

- [One-step rewriting](step.md)

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Section 2, pp. 552–553 (semi-Thue systems, termination on a word and the termination problem). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
