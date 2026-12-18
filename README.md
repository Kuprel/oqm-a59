# A finite-size reversal for depth-one QAOA

On 17 December 2026, [Open Quantum Problems](https://openquantumproblems.com/p/A59) marked A59 **Claimed solved** and awarded the **Lean verified** badge to [commit `4978282`](https://github.com/Kuprel/oqm-a59/tree/4978282145afb335de1c32c5df62867ca87effef). The [maintainer closed issue #142](https://github.com/jpbruneton/open_quantum_problems/issues/142#issuecomment-7814372387) after accepting the depth-one counterexample. Lean starts from the exact energy formula. The manuscript appendix derives that formula from the circuit.

[Original proof](output/pdf/A59.pdf) · [Smaller witness addendum](output/pdf/A59-smaller.pdf) · [Energy definition](A59/Formula.lean) · [Verification log](output/verification.txt)

The [AI-assisted review](https://github.com/jpbruneton/open_quantum_problems/blob/d68c1bb267d008830a1a835ff752b54993f17d71/docs/reviews/2026-12-17-literature-update.md#issue-142-a59-a-depth-one-counterexample-brett-kuprel) matched the definitions to the source, checked the derivation and rational bounds, and tested the formula against a circuit simulation. An independent numerical evaluation gave a finite-to-limit energy ratio of approximately **1.0216**. The reviewers inspected the Lean source without rerunning the build. The [original local verification log](output/verification-4978282.txt) records the axiom checks and kernel replay for the submitted proof.

## Reviewed counterexample

The conjecture appears in Section IV.A of [Khan, Boulebnane, Larson and Shaydulin, arXiv:2612.19258v1](https://arxiv.org/abs/2612.19258v1). We use their ordered-tuple pure Gaussian spin glass, equations (2) and (5)–(9).

Fix depth $p=1$, spin order $q=10^{12}$ and finite size $n=15{,}400{,}000$. There is a pair of real angles $(\gamma,\beta)$ such that

$$
0<\nu_1(\gamma,\beta)=\max_{g,a\in\mathbb R}\nu_1(g,a),
\qquad
\nu(1,n;\gamma,\beta)>\frac{101}{100}\,\nu_1(\gamma,\beta).
$$

The finite and limiting energies use the same angles. The limit sends the size to infinity **at fixed $q$**. The finite example has $q\gg n$. Repetition of sites within a tuple is explicitly allowed in Section II.A of the [source paper](https://arxiv.org/pdf/2612.19258v1#page=3) and in the catalogue's sum.

The mechanism is cancellation of repeated Pauli factors. In a large system at fixed $q$, typically all $q$ sites are distinct. In this finite example, about half of the $n$ sites occur with odd multiplicity. At the thermodynamic optimum their total phase is near $\pi/2$, and the damping term is small. A bound on the second moment suffices to prove a strict gain.

**Open variants.** The counterexample leaves open the restriction $n\ge q$, the large-$n$ behavior at each fixed $q$ (especially $3\le q\le 8$), distinct-site couplings and depths $p\ge 2$.

## Smaller witness after review

The [maintainer’s numerical scan](https://github.com/jpbruneton/open_quantum_problems/issues/142#issuecomment-7814372387) suggested trying $q=150{,}000$ and $n=3{,}500$. At exactly these values, [`A59.Smaller.counterexample`](Smaller.lean) proves a gain **greater than 0.4%** at a global thermodynamic maximizer. The [two-page addendum](output/pdf/A59-smaller.pdf) gives the estimates. This proof was developed after the review of `4978282`. Both witnesses use $q>n$.

The key estimate keeps the common damping factor $H=\exp(-\gamma^2 n/q)$. For a Hamming distance $0<d<n$, the exact damping differs from $H$ by at most $10^{-9}$. The endpoints $d=0,n$ are even, so their terms have zero imaginary part. Let $K$ count sites of odd multiplicity. Using both the mean and the second moment of $n-2K$ gives, in units of $2\gamma/q$,

$$
F_n>0.94703>\frac{251}{250}\cdot 0.94325>\frac{251}{250}F_\infty.
$$

## Formal statement and scope

The Lean problem uses the exact disorder-averaged depth-one energy in [equations (56)–(57), page 8](https://arxiv.org/pdf/2612.19258v1#page=8). In the pure model $\xi(s)=s^q/q$. The definitions `A59.P`, `A59.Mj`, `A59.M` and `A59.nu` in [Formula.lean](A59/Formula.lean) implement the forward coefficients, binomial moment, combined moment and signed energy. `A59.nuOne` is the limit of this same function.

| Lean declaration | What it proves |
| --- | --- |
| `A59.nu_eq_energy` | The forward expression equals the backward evaluation used for estimates, including the sign and factor $2\gamma/q$. |
| `A59.nuOne_limit` | For every positive spin order and all real angles the sequence converges to the quantity used as the thermodynamic objective. |
| [`A59.counterexample`](A59.lean) | A finite advantage exceeding 1% at a global thermodynamic maximizer for the original witness. |
| [`A59.Smaller.counterexample`](Smaller.lean) | A finite advantage exceeding 0.4% at a global thermodynamic maximizer for the smaller witness. |
| `A59.refutation` | Negation of the proposed universal depth-one inequality for $q\ge3$ and $n\ge1$. There are no hypotheses. |

The [manuscript appendix](output/pdf/A59.pdf#page=4) derives the source formula from the Gaussian circuit by integration by parts. This physical identification is outside Lean. The proof from the exact energy formula through the counterexample is formalized, including existence of a maximizer, the limit, angle bounds and all numerical inequalities. No optimizer, simulation, floating-point calculation or external certificate is used by Lean.

### Proof map

1. [Model](A59/Model.lean), [Formula](A59/Formula.lean) and [Limit](A59/Limit.lean) give the two evaluations and the limit.
2. [Maximum](A59/Maximum.lean), [Stationary](A59/Stationary.lean) and [Polar](A59/Polar.lean) reduce the unrestricted optimization, establish its first-order conditions and recover physical angles with positive limiting energy.
3. [Bounds](A59/Bounds.lean) encloses $4\gamma^2$ in $(23,25)$ and bounds the limiting energy. [Finite](A59/Finite.lean) and [Witness](A59/Witness.lean) bound the finite sum by controlling the odd-site count and Gaussian damping.
4. [A59.lean](A59.lean) combines the original bounds and negates the universal claim.
5. [Smaller.lean](Smaller.lean) imports `A59`, bounds $4\gamma^2$ between $8.7$ and $8.94$ at the new $q$, and proves the smaller example. Both final counterexamples are unconditional.

## Reproduction

Use Lean **4.33.0** and Mathlib **v4.33.0** at [db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d). The toolchain and Lake manifest are pinned. From the root of this project, with Elan and Python 3 installed, run

```sh
lake exe cache get
./verify.sh
```

The [verification script](verify.sh) checks both witnesses in one run.

1. [`check_circuit.py`](check_circuit.py) compares the recurrence with a direct Gaussian-averaged circuit expansion on 90 small cases, including $q>n$, to absolute tolerance $10^{-12}$. It uses only the Python standard library.
2. `lake build A59` builds both library roots, `A59` and `Smaller`. [`Audit.lean`](Audit.lean) prints the definitions and statements. The script checks each of the five axiom reports against `[propext, Classical.choice, Quot.sound]`.
3. `lake env leanchecker -v A59 Smaller` replays all eleven modules. The script checks the replay list against the source files.

The [combined verification log](output/verification.txt) ends with

```text
All five dependency checks and kernel replay for both A59 witnesses passed.
```

The [first standalone check](output/smaller-verification.txt) also records the SHA-256 digest of the smaller proof. Both proofs use inequalities in Lean and are independent of the Python checks.

## Manuscripts

The [original paper](A59.tex) can be typeset with `tectonic A59.tex`. The supplied PDF also has running heads and page numbers. To typeset the [addendum](Smaller.tex) with matching page marks, install Tectonic and uv and run `uv run render_smaller.py`. The rendering tools are optional for proof verification.
