# Termination of a semi-Thue system on a word

A *semi-Thue system* $T = (\Sigma, R)$ consists of a finite alphabet $\Sigma$ and a set of rules
$R \subseteq \Sigma^* \times \Sigma^*$; it is an *$n$-rule system* when $R$ has $n$ elements. For words
$u, v \in \Sigma^*$ one writes $u \to_T v$ when

$$u = u_1 x u_2 \quad \text{and} \quad v = u_1 y u_2 \qquad \text{for some } u_1, u_2 \in \Sigma^* \text{ and some rule } (x, y) \in R,$$

and $\to_T^*$ for the reflexive and transitive closure of $\to_T$, so that $u \to_T^* v$ holds exactly when $u = v$
or some finite sequence $u = v_1 \to_T v_2 \to_T \cdots \to_T v_m = v$ exists.

The system $T$ *terminates on* a word $w_0 \in \Sigma^*$ when there is no infinite sequence of words

$$w_0 \to_T w_1 \to_T w_2 \to_T \cdots,$$

that is, when every derivation starting from $w_0$ has finite length. The *termination problem* asks, for a
semi-Thue system $T$ and a word $w_0$, whether $T$ terminates on $w_0$; for a fixed system $T$ the input is the
word $w_0$ alone.

## Depends on

- [One-step rewriting](step.md)
- [Derivations in a string rewriting system](derives.md)

## Proof depends on

None.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Section 2 (semi-Thue systems, the rewriting relation and its closure, termination on a word and the termination problem). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version). The source states termination as the absence of an infinite sequence $w_1, w_2, \ldots$ with $w_i \to_T w_{i+1}$, read here through its own gloss, "all derivations starting from $w_0$ are of finite length".
