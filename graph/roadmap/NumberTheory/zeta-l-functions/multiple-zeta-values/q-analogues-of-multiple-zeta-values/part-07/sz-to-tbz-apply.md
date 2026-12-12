# Coefficients of the SZ-to-TBZ translation

The coefficient of the empty word is one
for the empty index, and if exactly one of the index and word is empty the coefficient is zero.
Otherwise multiply the translated tail's coefficient by the first-letter weight. An SZ zero
has weight $+1$ at the letter $1$, $-1$ at $\bar 1$, and zero elsewhere. A positive SZ letter
$a$ has weight $(-1)^{a-1}$ at $\bar 1$, $(-1)^{a-j}$ at numbered letters $2 \le j \le a$,
and zero elsewhere.
