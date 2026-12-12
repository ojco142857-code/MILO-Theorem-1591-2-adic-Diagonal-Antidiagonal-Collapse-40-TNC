/-
  Teorema #1591 de MILO — Colapso diagonal y antidiagonal en el régimen s_q = w_q = s_r = 1 (40 TNC)
  Identificador base: MILO_Seccion_8_172.colapso_diagonal_y_antidiagonal_TNC_8_172
  Fuente interna: FORMAL_N3/TNC40_Unicidad2Adica_y_Mod64_8_172.lean (líneas 221–240, Sección 8.172)
  Autor: Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia)
  Verificación: Lean 4.36.0 + Mathlib (verificación completa sobre axiomas estándar).
-/
import Mathlib.Tactic.NormNum
import Teorema1591ColapsoDiagonalAntidiagonalTNC

namespace MILO_Seccion_8_172

/-- **Motor 1 — Puente algebraico desde Posición 1 y Posición 2 del segundo eje y equivalencia exacta:**
Cuando `s_q = 1, w_q = 1, s_r = 1`, tanto la Posición 1 (`2 * q_v - t = r_v`) como la Posición 2
(`2 * t - q_v = r_v`) del segundo eje de `40 TNC` colapsan a `A + u_r k = A + ε_r u_r j` en `ZMod (2^N)`.
Bajo `u_r % 2 = 1` y `ε_r ∈ {+1, -1}` se establece:
1. La equivalencia exacta `(A + u_r k = A + ε_r u_r j) ↔ (k = ε_r j)` en `ZMod (2^N)`;
2. La identidad cuadrática `(k : ZMod (2^N)) ^ 2 = (j : ZMod (2^N)) ^ 2` para ambos signos `ε_r`. -/
theorem puente_segundo_eje_pos1_pos2_1591
    (N : ℕ) (ur k j er : ℤ) (A : ZMod (2 ^ N))
    (hur : ur % 2 = 1) (her : er = 1 ∨ er = -1) :
    let t : ZMod (2 ^ N) := A + (ur : ZMod (2 ^ N)) * k
    let qv : ZMod (2 ^ N) := (1 : ZMod (2 ^ N)) * (A + (1 : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * k)
    let rv : ZMod (2 ^ N) := (1 : ZMod (2 ^ N)) * (A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j)
    (((2 * qv - t = rv) ∨ (2 * t - qv = rv)) ↔
      ((k : ZMod (2 ^ N)) = (er : ZMod (2 ^ N)) * (j : ZMod (2 ^ N)))) ∧
    (((2 * qv - t = rv) ∨ (2 * t - qv = rv)) →
      (k : ZMod (2 ^ N)) ^ 2 = (j : ZMod (2 ^ N)) ^ 2) := by
  intro t qv rv
  have heq_pos : ((2 * qv - t = rv) ∨ (2 * t - qv = rv)) ↔
      (A + (ur : ZMod (2 ^ N)) * k = A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j) := by
    constructor
    · rintro (h | h) <;> (dsimp only [t, qv, rv] at h; linear_combination h)
    · intro h
      left
      dsimp only [t, qv, rv]
      linear_combination h
  have hiff : (A + (ur : ZMod (2 ^ N)) * k = A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j) ↔
      ((k : ZMod (2 ^ N)) = (er : ZMod (2 ^ N)) * (j : ZMod (2 ^ N))) := by
    constructor
    · intro hax
      have hcol := colapso_diagonal_y_antidiagonal_TNC_8_172 N ur k j er A hur her hax
      rcases her with rfl | rfl
      · simpa using hcol.1 rfl
      · have hsum := hcol.2 rfl
        linear_combination hsum
    · intro hkj
      linear_combination (ur : ZMod (2 ^ N)) * hkj
  have hmain : ((2 * qv - t = rv) ∨ (2 * t - qv = rv)) ↔
      ((k : ZMod (2 ^ N)) = (er : ZMod (2 ^ N)) * (j : ZMod (2 ^ N))) :=
    heq_pos.trans hiff
  refine ⟨hmain, ?_⟩
  intro hpos
  have hkj := hmain.mp hpos
  rcases her with rfl | rfl
  · rw [hkj]; ring
  · rw [hkj]; ring

/-- **Motor 2 — Descenso entero 2-ádico, divisibilidad de `k² - j²` y unicidad de `j`:**
Bajo `u_r % 2 = 1`, `ε_r ∈ {+1, -1}` y la ecuación del segundo eje `A + u_r k = A + ε_r u_r j`
en `ZMod (2^N)`:
1. Si `ε_r = +1`, entonces `(2 : ℤ) ^ N ∣ (k - j)`;
2. Si `ε_r = -1`, entonces `(2 : ℤ) ^ N ∣ (k + j)`;
3. Incondicionalmente para ambos signos, `(2 : ℤ) ^ N ∣ (k ^ 2 - j ^ 2)`;
4. Unicidad de `j`: si otro entero `j'` satisface la misma ecuación con el mismo `(A, u_r, k, ε_r)`,
   entonces `(j : ZMod (2^N)) = (j' : ZMod (2^N))`. -/
theorem descenso_2adico_y_cuadrado_k_j_1591
    (N : ℕ) (ur k j er : ℤ) (A : ZMod (2 ^ N))
    (hur : ur % 2 = 1) (her : er = 1 ∨ er = -1)
    (haxis2 : A + (ur : ZMod (2 ^ N)) * k = A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j) :
    (er = 1 → ((2 : ℤ) ^ N) ∣ (k - j)) ∧
    (er = -1 → ((2 : ℤ) ^ N) ∣ (k + j)) ∧
    (((2 : ℤ) ^ N) ∣ (k ^ 2 - j ^ 2)) ∧
    (∀ j' : ℤ, A + (ur : ZMod (2 ^ N)) * k = A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j' →
      (j : ZMod (2 ^ N)) = (j' : ZMod (2 ^ N))) := by
  have hcol := colapso_diagonal_y_antidiagonal_TNC_8_172 N ur k j er A hur her haxis2
  have h1 : er = 1 → ((2 : ℤ) ^ N) ∣ (k - j) := by
    intro he
    have hk := hcol.1 he
    have h0 : ((k - j : ℤ) : ZMod (2 ^ N)) = 0 := by push_cast; exact sub_eq_zero.mpr hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    simpa using h0
  have h2 : er = -1 → ((2 : ℤ) ^ N) ∣ (k + j) := by
    intro he
    have hk := hcol.2 he
    have h0 : ((k + j : ℤ) : ZMod (2 ^ N)) = 0 := by push_cast; exact hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    simpa using h0
  have h3 : ((2 : ℤ) ^ N) ∣ (k ^ 2 - j ^ 2) := by
    have hfac : k ^ 2 - j ^ 2 = (k - j) * (k + j) := by ring
    rw [hfac]
    rcases her with rfl | rfl
    · exact dvd_mul_of_dvd_left (h1 rfl) (k + j)
    · exact dvd_mul_of_dvd_right (h2 rfl) (k - j)
  have h4 : ∀ j' : ℤ, A + (ur : ZMod (2 ^ N)) * k = A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j' →
      (j : ZMod (2 ^ N)) = (j' : ZMod (2 ^ N)) := by
    intro j' haxis2'
    have hcol' := colapso_diagonal_y_antidiagonal_TNC_8_172 N ur k j' er A hur her haxis2'
    rcases her with rfl | rfl
    · rw [← hcol.1 rfl, ← hcol'.1 rfl]
    · have ha := hcol.2 rfl
      have hb := hcol'.2 rfl
      linear_combination ha - hb
  exact ⟨h1, h2, h3, h4⟩

/-- **Motor 3 — Necesidad estricta de la hipótesis de imparidad `u_r % 2 = 1`:**
1. Testigo explícito en `ZMod 4` para `ε_r = +1` con `u_r = 2` par: `(k, j) = (1, 3)` cumple
   `3 + 2·1 = 3 + 2·3` en `ZMod 4`, pero `(1 : ZMod 4) ≠ (3 : ZMod 4)`.
2. Testigo explícito en `ZMod 4` para `ε_r = -1` con `u_r = 2` par: `(k, j) = (1, 1)` cumple
   `3 + 2·1 = 3 - 2·1` en `ZMod 4`, pero `(1 : ZMod 4) + (1 : ZMod 4) ≠ 0`.
3. Contraejemplo universal: para todo `N ≥ 1`, todo `u_r` par (`2 ∣ u_r`) y todo `A : ZMod (2^N)`,
   el par `(k, j) = (0, 2^(N-1))` satisface `A + u_r · 0 = A + u_r · 2^(N-1)` en `ZMod (2^N)`
   pero `(0 : ZMod (2^N)) ≠ (2^(N-1) : ZMod (2^N))`. -/
theorem necesidad_imparidad_ur_y_contraejemplo_par_1591 :
    (((3 : ZMod 4) + (2 : ZMod 4) * (1 : ZMod 4) = (3 : ZMod 4) + (1 : ZMod 4) * (2 : ZMod 4) * (3 : ZMod 4)) ∧
      ((1 : ZMod 4) ≠ (3 : ZMod 4))) ∧
    (((3 : ZMod 4) + (2 : ZMod 4) * (1 : ZMod 4) = (3 : ZMod 4) + (-1 : ZMod 4) * (2 : ZMod 4) * (1 : ZMod 4)) ∧
      ((1 : ZMod 4) + (1 : ZMod 4) ≠ 0)) ∧
    (∀ (N : ℕ) (ur : ℤ) (A : ZMod (2 ^ N)), 1 ≤ N → (2 : ℤ) ∣ ur →
      let j : ℤ := (2 : ℤ) ^ (N - 1)
      (A + (ur : ZMod (2 ^ N)) * (0 : ZMod (2 ^ N)) =
        A + (1 : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * (j : ZMod (2 ^ N))) ∧
      ((0 : ZMod (2 ^ N)) ≠ (j : ZMod (2 ^ N)))) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  intro N ur A hN h2ur
  dsimp only
  rcases h2ur with ⟨m, rfl⟩
  have hpow : (2 : ℤ) * (2 : ℤ) ^ (N - 1) = (2 : ℤ) ^ N := by
    cases N with
    | zero => omega
    | succ n => simp [pow_succ, mul_comm]
  constructor
  · have hzero : (((2 * m) * (2 : ℤ) ^ (N - 1) : ℤ) : ZMod (2 ^ N)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨m, ?_⟩
      have hcast : ((2 ^ N : ℕ) : ℤ) = (2 : ℤ) ^ N := by norm_cast
      rw [hcast, ← hpow]
      ring
    have hmul : ((2 * m : ℤ) : ZMod (2 ^ N)) * (((2 : ℤ) ^ (N - 1) : ℤ) : ZMod (2 ^ N)) = 0 := by
      simpa [Int.cast_mul] using hzero
    linear_combination -hmul
  · intro heq
    have h0 : (((2 : ℤ) ^ (N - 1) : ℤ) : ZMod (2 ^ N)) = 0 := heq.symm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    rcases h0 with ⟨q, hq⟩
    have hcast : ((2 ^ N : ℕ) : ℤ) = (2 : ℤ) ^ N := by norm_cast
    rw [hcast, ← hpow] at hq
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (N - 1) := by positivity
    have h1 : (1 : ℤ) = 2 * q := by nlinarith
    omega

/-- **Motor 4 — Testigos aritméticos exactos en el régimen real `mod 64` (`2⁶`, `u_r = 17`, `A = 3`):**
1. Rama diagonal (`ε_r = +1`): `(k, j) = (7, 71)` satisface `3 + 17·7 = 3 + 17·71` en `ZMod 64`,
   `(7 : ZMod 64) = (71 : ZMod 64)` y `64 ∣ (71 - 7)`.
2. Rama antidiagonal (`ε_r = -1`): `(k, j) = (5, 59)` satisface `3 + 17·5 = 3 - 17·59` en `ZMod 64`,
   `(5 : ZMod 64) + (59 : ZMod 64) = 0` y `64 ∣ (59² - 5²)` (`3456 = 64 · 54`). -/
theorem testigos_mod64_TNC_1591 :
    (((3 : ZMod 64) + (17 : ZMod 64) * (7 : ZMod 64) = (3 : ZMod 64) + (17 : ZMod 64) * (71 : ZMod 64)) ∧
      ((7 : ZMod 64) = (71 : ZMod 64)) ∧ ((64 : ℤ) ∣ (71 - 7))) ∧
    (((3 : ZMod 64) + (17 : ZMod 64) * (5 : ZMod 64) = (3 : ZMod 64) + (-1 : ZMod 64) * (17 : ZMod 64) * (59 : ZMod 64)) ∧
      ((5 : ZMod 64) + (59 : ZMod 64) = 0) ∧ ((59 : ℤ) ^ 2 - 5 ^ 2 = 64 * 54)) := by
  refine ⟨⟨by decide, by decide, ⟨1, by norm_num⟩⟩, ⟨by decide, by decide, by norm_num⟩⟩

/-- **Teorema Maestro — Teorema #1591 de MILO (`colapso_diagonal_y_antidiagonal_TNC_8_172`):**
Reúne exactamente tres afirmaciones formales:
1. El Teorema `#1591`: colapso diagonal (`k = j` si `ε_r = +1`) y antidiagonal (`k + j = 0` si `ε_r = -1`)
   en `ZMod (2^N)` para todo `N`, todo `u_r` impar y todo `A : ZMod (2^N)`;
2. El puente desde Posición 1 y Posición 2 del segundo eje hacia la identidad cuadrática `k² = j²`
   en `ZMod (2^N)` y el descenso entero `(2 : ℤ)^N ∣ (k² - j²)`;
3. La necesidad estricta de `u_r % 2 = 1`: para todo `N ≥ 1` y todo `u_r` par, existe `j = 2^(N-1)`
   que viola el colapso diagonal respecto de `k = 0`. -/
theorem teorema_1591_maestro_colapso_diagonal_antidiagonal_tnc :
    (∀ (N : ℕ) (ur k j er : ℤ) (A : ZMod (2 ^ N)),
      ur % 2 = 1 → (er = 1 ∨ er = -1) →
      A + (ur : ZMod (2 ^ N)) * k = A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j →
      (er = 1 → (k : ZMod (2 ^ N)) = (j : ZMod (2 ^ N))) ∧
      (er = -1 → (k : ZMod (2 ^ N)) + (j : ZMod (2 ^ N)) = 0)) ∧
    (∀ (N : ℕ) (ur k j er : ℤ) (A : ZMod (2 ^ N)),
      ur % 2 = 1 → (er = 1 ∨ er = -1) →
      let t : ZMod (2 ^ N) := A + (ur : ZMod (2 ^ N)) * k
      let qv : ZMod (2 ^ N) := (1 : ZMod (2 ^ N)) * (A + (1 : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * k)
      let rv : ZMod (2 ^ N) := (1 : ZMod (2 ^ N)) * (A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j)
      ((2 * qv - t = rv) ∨ (2 * t - qv = rv)) →
      (k : ZMod (2 ^ N)) ^ 2 = (j : ZMod (2 ^ N)) ^ 2 ∧ ((2 : ℤ) ^ N) ∣ (k ^ 2 - j ^ 2)) ∧
    (∀ (N : ℕ) (ur : ℤ) (A : ZMod (2 ^ N)), 1 ≤ N → (2 : ℤ) ∣ ur →
      let j : ℤ := (2 : ℤ) ^ (N - 1)
      (A + (ur : ZMod (2 ^ N)) * (0 : ZMod (2 ^ N)) =
        A + (1 : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * (j : ZMod (2 ^ N))) ∧
      ((0 : ZMod (2 ^ N)) ≠ (j : ZMod (2 ^ N)))) := by
  refine ⟨fun N ur k j er A hur her hax =>
            colapso_diagonal_y_antidiagonal_TNC_8_172 N ur k j er A hur her hax,
          ?_, necesidad_imparidad_ur_y_contraejemplo_par_1591.2.2⟩
  intro N ur k j er A hur her t qv rv hpos
  have hsq := (puente_segundo_eje_pos1_pos2_1591 N ur k j er A hur her).2 hpos
  have hax : A + (ur : ZMod (2 ^ N)) * k = A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j := by
    rcases hpos with h | h <;> (dsimp only [t, qv, rv] at h; linear_combination h)
  have hdvd := (descenso_2adico_y_cuadrado_k_j_1591 N ur k j er A hur her hax).2.2.1
  exact ⟨hsq, hdvd⟩

#print axioms colapso_diagonal_y_antidiagonal_TNC_8_172
#print axioms puente_segundo_eje_pos1_pos2_1591
#print axioms descenso_2adico_y_cuadrado_k_j_1591
#print axioms necesidad_imparidad_ur_y_contraejemplo_par_1591
#print axioms testigos_mod64_TNC_1591
#print axioms teorema_1591_maestro_colapso_diagonal_antidiagonal_tnc

end MILO_Seccion_8_172
