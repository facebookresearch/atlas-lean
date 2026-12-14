# Counter state representing a single-tape configuration

`represents pc c s` holds when
there are bit lists `l` and `r` whose blank-padded tapes are the left and right halves of the tape
of `c`, and `atBoundary pc q b (bitsVal l) (bitsVal r) s` holds for the state `q` and the scanned
bit `b` of `c`; `bitsVal` reads a bit list least significant bit first.
