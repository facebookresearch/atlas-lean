# Running a Turing machine on colored tokens

Let $M$ be a deterministic single-tape Turing machine with finite state set $Q$, finite tape alphabet $\Gamma$ with a blank symbol, and a partial transition function $\delta\colon Q\times\Gamma\rightharpoonup Q\times\Gamma\times\{\mathrm L,\mathrm R\}$: in state $q$ reading $s$ it writes $s'$, moves its head one cell in direction $d$ and enters $q'$ when $\delta(q,s)=(q',s',d)$, and halts when $\delta(q,s)$ is undefined. Represent a configuration $(q,T,h)$, with $T$ finitely many cells not blank, by $q$ and the tokens of $(T,h,I)$ for a finite interval $I$ as on the page [A Turing machine tape as a set of colored tokens with numbers](turing-tapes-as-sets-of-colored-tokens.md).

Then one step of $M$ is computed from $q$ and the tokens alone. Let $s$ be the symbol of the unique token of toughness $2$.

1. If $\delta(q,s)$ is undefined, $M$ halts in this configuration.
2. If $\delta(q,s)=(q',s',d)$, the next configuration has state $q'$, and its tokens, for the interval $I\cup\{h-1\}$ if $d=\mathrm L$ and $I\cup\{h+1\}$ if $d=\mathrm R$, are obtained by: removing the token of toughness $2$; adding a token with symbol $s'$ and toughness $2$, white if $d=\mathrm L$ and green if $d=\mathrm R$; adding $1$ to the toughness of each token of that color and subtracting $1$ from the toughness of each token of the other color; and, if no token of toughness $2$ remains, adding one with the blank symbol and the color of the token added in this step (white for $\mathrm L$, green for $\mathrm R$). The color of the token of toughness $2$ is never read and that token is removed before the next shift, so this choice makes the procedure deterministic, and the correspondence below holds as well for any other choice of that color.

So the state and the symbol on the removed token determine the new state, the added token and the direction, and by induction on the number of steps the run of $M$ from $(q,T,h)$ corresponds step by step to the run of this procedure from $q$ and the tokens of $(T,h,I)$: $M$ halts after $n$ steps exactly when the procedure reaches, after $n$ steps, a state $q$ and a token of toughness $2$ with symbol $s$ such that $\delta(q,s)$ is undefined.

## Depends on

- [A Turing machine tape as a set of colored tokens with numbers](turing-tapes-as-sets-of-colored-tokens.md): tokens of a tape configuration.

## Proof depends on

- [A Turing machine tape as a set of colored tokens with numbers](turing-tapes-as-sets-of-colored-tokens.md): the tokens of the configuration after writing $s'$ and moving left or right are obtained from the old ones by the four operations.
- Induction on the number of steps (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
