# Wrong length

After any prefix, a final frame closed by `endTok` whose body does not
have `l + r` bits, fewer or more (past the saturation point of the count included), is
rejected: the token list has no accepted `Translates` result for any output. Rejection happens
only at `endTok`, so `runOut` still contains the bits emitted before validation.
