# A finite-size reversal for depth-one QAOA

This is a proposed counterexample to [Open Quantum Problems A59](https://openquantumproblems.com/p/A59), pending independent assessment. The result uses the ordered-tuple pure Gaussian spin glass in [Khan, Boulebnane, Larson and Shaydulin, arXiv:2612.19258v1](https://arxiv.org/abs/2612.19258v1), equations (2) and (5)–(9), with the conjecture in Section IV.A.

[Read the four-page proof](output/pdf/A59.pdf) · [Inspect the Lean statement](A59.lean) · [Check the energy definition](A59/Formula.lean)

## Result

Fix depth $p=1$, spin order $q=10^{12}$ and finite size $n=15{,}400{,}000$. There is a pair of real angles $(\gamma,\beta)$ such that

$$
0<\nu_1(\gamma,\beta)=\max_{g,a\in\mathbb R}\nu_1(g,a),
\qquad
\nu(1,n;\gamma,\beta)>\frac{101}{100}\,\nu_1(\gamma,\beta).
$$

The finite and limiting energies use the same angles. The limit sends the size to infinity **at fixed $q$**. The finite example has $q>n$. Repetition of sites within a tuple is explicitly allowed in Section II.A of the [source paper](https://arxiv.org/pdf/2612.19258v1#page=3) and in the catalogue's sum. A distinct-site variant or a requirement $n\ge q$ would give a different question. The result makes no claim about that restriction or about low spin orders.

The mechanism is cancellation of repeated Pauli factors. In a large system at fixed $q$, typically all $q$ sites are distinct. In this finite example, about half of the $n$ sites occur with odd multiplicity. At the thermodynamic optimum their total phase is near $\pi/2$, and the damping term is small. A bound on the second moment suffices to prove a strict gain.

## Formal statement and scope

The Lean problem uses the exact disorder-averaged depth-one energy in [equations (56)–(57), page 8](https://arxiv.org/pdf/2612.19258v1#page=8). In the pure model $\xi(s)=s^q/q$. The definitions `A59.P`, `A59.Mj`, `A59.M` and `A59.nu` in [Formula.lean](A59/Formula.lean) implement the forward coefficients, binomial moment, combined moment and signed energy. `A59.nuOne` is the limit of this same function.

| Lean declaration | What it proves |
| --- | --- |
| `A59.nu_eq_energy` | The forward expression equals the backward evaluation used for estimates, including the sign and factor $2\gamma/q$. |
| `A59.nuOne_limit` | For every positive spin order and all real angles the sequence converges to the quantity used as the thermodynamic objective. |
| `A59.counterexample` | Existence of a globally optimal real angle pair with positive limiting energy and a finite advantage exceeding 1%. There are no hypotheses. |
| `A59.refutation` | Negation of the proposed universal depth-one inequality for $q\ge3$ and $n\ge1$. There are no hypotheses. |

The [manuscript appendix](output/pdf/A59.pdf#page=4) derives the source formula from the Gaussian circuit by integration by parts. This physical identification is outside Lean. The proof from the exact energy formula through the counterexample is formalized, including existence of a maximizer, the limit, angle bounds and all numerical inequalities. No optimizer, simulation, floating-point calculation or external certificate is used by Lean.

### Proof map

1. [Model](A59/Model.lean), [Formula](A59/Formula.lean) and [Limit](A59/Limit.lean) give the two evaluations and the limit.
2. [Maximum](A59/Maximum.lean), [Stationary](A59/Stationary.lean) and [Polar](A59/Polar.lean) reduce the unrestricted optimization, establish its first-order conditions and recover physical angles with positive limiting energy.
3. [Bounds](A59/Bounds.lean) encloses $4\gamma^2$ in $(23,25)$ and bounds the limiting energy. [Finite](A59/Finite.lean) and [Witness](A59/Witness.lean) bound the finite sum by controlling the odd-site count and Gaussian damping.
4. [A59.lean](A59.lean) combines the bounds and negates the universal claim.

## Reproduction

Use Lean **4.33.0** and Mathlib **v4.33.0** at [db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d). The toolchain and Lake manifest are pinned. From the root of this project, with Lean's Elan toolchain manager installed, run

```sh
lake exe cache get
./verify.sh
```

The [verification script](verify.sh) builds the project with `lake build A59`, prints the definitions and theorem statements via `lake env lean Audit.lean`, checks all four axiom reports against `[propext, Classical.choice, Quot.sound]`, then runs `lake env leanchecker -v A59` to replay the ten project modules. The expected final line is

```text
All four dependency checks and the A59 kernel replay passed.
```

An optional [Python cross-check](check_circuit.py) compares the recurrence with a direct expansion over the input, output and conjugate input spin strings, using the Gaussian covariance to evaluate each term. Run `python3 check_circuit.py` with the standard library. It checks 90 small cases to absolute tolerance $10^{-12}$, including $q>n$. The large witness is verified by inequalities in Lean.

The editable [manuscript source](A59.tex) can be typeset with `tectonic A59.tex`. The supplied PDF also has running heads and page numbers.

## Provenance

OpenAI Codex selected this problem at the user's request, searched the literature, developed the proof, wrote the Lean formalization and numerical checks, ran verification and drafted the manuscript and submission materials. Independent assessment and catalogue status are for the reviewers to determine.
