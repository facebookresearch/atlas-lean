# Evaluation of word-RAM operations

For a natural width $w$, the two arguments are
unsigned $w$-bit words and the result is reduced modulo $2^w$. Division rounds down; division
by zero gives zero and remainder by zero gives the dividend. Complement ignores the second
argument. Shifts use the second argument as the distance, filling with zeros, and comparisons
return one for true and zero for false before reduction. At width zero the only word is zero.
