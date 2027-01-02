# Reading a prefix in deletion-sized steps

Let a tag system have deletion number $\beta\ge1$ and appendant $\alpha(a)$ for each letter $a$. Number word positions from zero. Let $P$ be a prefix of an initial word $P R$, with $N=|P|$ and $|R|\ge\beta-1$. Put $q=\lceil N/\beta\rceil$. Then the first $q$ steps all succeed, read exactly the letters of $P$ at positions $j\beta$ for $0\le j<q$, and leave the word

$$
\operatorname{drop}_{q\beta-N}(R)\,\alpha(P_0)\,\alpha(P_\beta)\cdots\alpha(P_{(q-1)\beta}).
$$

Here $\operatorname{drop}_s$ removes the first $s$ letters and the list of appendants is empty when $q=0$. In any block of $P$ starting at position $s$ with length $L$, the local positions read are exactly the $i$ with $0\le i<L$ and $i\equiv -s\pmod\beta$, in increasing order.

## Depends on

- [Tag systems](tag-systems-and-cyclic-tag-systems.md) with deletion before appending.
- Prefixes and concatenation of finite words, with length counting letters.

## Proof depends on

- [A successful tag step](step-eq-some-iff.md) splits off a full deletion block from the word before appending.
- [A missing tag step](step-eq-none-iff.md) occurs exactly below the deletion length.

## Expansion

Check the deletion convention against the source. Track the untouched part of the initial word separately from the accumulated appendants. Include the empty prefix and the last deletion crossing into the suffix.

## Sources

- T. Neary, *Undecidability in binary tag systems and the Post correspondence problem for five pairs of words*, DOI 10.4230/LIPIcs.STACS.2015.649, for the binary simulation problem. The block calculation is derived here.
