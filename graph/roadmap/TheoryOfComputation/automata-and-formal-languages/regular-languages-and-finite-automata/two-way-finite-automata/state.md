# State

One control state, given by four flags: `readsRight` (the state reads the symbol to the right of
the head's cut; when the flag is false it reads the symbol to the left), `initial`, `halting` and
`final`. A machine lists its states and refers to them by position.
