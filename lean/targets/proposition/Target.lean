import Mathlib

/-- `m_n = (n+1)!` (source, Section 2). -/
def klM (n : ℕ) : ℕ := (n + 1).factorial

/-- The pair `(U_n, V_n)`: `U_0 = 0`, `V_0 = 1`, `U_{n+1} = U_n^{2m_n} V_n^{m_n}`,
`V_{n+1} = U_n^{m_n} V_n^{2m_n}` (source, equation (1)). -/
def klWords : ℕ → List (Fin 2) × List (Fin 2)
  | 0 => ([0], [1])
  | n + 1 =>
    ((List.replicate (2 * klM n) (klWords n).1).flatten ++
        (List.replicate (klM n) (klWords n).2).flatten,
      (List.replicate (klM n) (klWords n).1).flatten ++
        (List.replicate (2 * klM n) (klWords n).2).flatten)

/-- `U_n`. -/
def klU (n : ℕ) : List (Fin 2) := (klWords n).1

/-- `V_n`. -/
def klV (n : ℕ) : List (Fin 2) := (klWords n).2

/-- The common length `H_n` (`H_0 = 1`, `H_{n+1} = 3 m_n H_n`). -/
def klH (n : ℕ) : ℕ := (klU n).length

/-- Letter `j` of the `n`-tile of type `b` (`false` = `U_n`, `true` = `V_n`). -/
def klTileLetter (n : ℕ) (b : Bool) (j : ℕ) : Fin 2 :=
  (if b then klV n else klU n).getD j 0

/-- The bi-infinite concatenation of `n`-tiles with type sequence `t : ℤ → Bool`, placed so that
the origin sits at position `θ` of tile number `0`; tile `k` occupies `[k H_n - θ, (k+1) H_n - θ)`. -/
def klConcat (n θ : ℕ) (t : ℤ → Bool) : ℤ → Fin 2 := fun i =>
  klTileLetter n (t ((i + θ) / (klH n : ℤ))) (((i + θ) % (klH n : ℤ)).toNat)

/-- `Y_n`: all bi-infinite concatenations of `U_n, V_n`, with every phase modulo `H_n`. -/
def klYn (n : ℕ) : Set (ℤ → Fin 2) :=
  {y | ∃ θ : ℕ, θ < klH n ∧ ∃ t : ℤ → Bool, y = klConcat n θ t}

/-- `Y = ⋂_n Y_n`. -/
def klY : Set (ℤ → Fin 2) := ⋂ n : ℕ, klYn n

/-- Lemma 2 (recognizability). For every `n`:
(a) every point of `Y_n` has a unique marked tiling (phase `θ < H_n` and type sequence);
(b) the marked tiling depends continuously on the point;
(c) on `Y`, the `(n+1)`-tiling refines into the `n`-tiling: phases are compatible and each
parent tile of type `U_{n+1}` (resp. `V_{n+1}`) splits into `n`-tiles of types
`0^{2m_n} 1^{m_n}` (resp. `0^{m_n} 1^{2m_n}`). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (∀ y ∈ klYn n, ∃! p : ℕ × (ℤ → Bool), p.1 < klH n ∧ y = klConcat n p.1 p.2) ∧
    (∃ f : klYn n → ℕ × (ℤ → Bool), Continuous f ∧
      ∀ y : klYn n, (f y).1 < klH n ∧ (y : ℤ → Fin 2) = klConcat n (f y).1 (f y).2) ∧
    (∀ y ∈ klY, ∀ θ' : ℕ, ∀ t' : ℤ → Bool, ∀ θ : ℕ, ∀ t : ℤ → Bool,
      θ' < klH (n + 1) → y = klConcat (n + 1) θ' t' → θ < klH n → y = klConcat n θ t →
      θ = θ' % klH n ∧
      ∀ k : ℤ, ∀ r : ℕ, r < 3 * klM n →
        t (3 * (klM n : ℤ) * k - ((θ' / klH n : ℕ) : ℤ) + (r : ℤ)) =
          (if t' k then decide (klM n ≤ r) else decide (2 * klM n ≤ r)))
