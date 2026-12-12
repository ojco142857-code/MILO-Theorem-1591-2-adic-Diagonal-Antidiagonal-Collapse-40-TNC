# Teorema #1591 de MILO — Colapso diagonal y antidiagonal 2-ádico en el régimen $s_q = w_q = s_r = 1$ de `40 TNC` ($c = 1$, $N_3$)

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Identificador Lean 4 / Lean 4 identifier:** `MILO_Seccion_8_172.colapso_diagonal_y_antidiagonal_TNC_8_172`  
**Fuente interna / Internal source:** `FORMAL_N3/TNC40_Unicidad2Adica_y_Mod64_8_172.lean` (líneas 29–69 y 221–240, Sección 8.172)  
**Dominio / Domain:** Cuadrados mágicos $3 \times 3$ de cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 sumas mágicas, primitividad), Nivel 3 ($N_3$: centros triprimos $E = p^{2a} q^{2b} r^{2c}$), rama $c = 1$, bloque `40 TNC`.

---

## Español — Resumen científico

Este paquete certifica de forma autocontenida y formalmente verificada en **Lean 4.36.0 + Mathlib** el **Teorema #1591 del Índice Maestro de MILO** (`colapso_diagonal_y_antidiagonal_TNC_8_172`), perteneciente a la Sección 8.172 del Nivel 3 ($N_3$, rama $c = 1$, bloque de las `40 TNC`).

### Enunciado y contenido matemático

En el levantamiento 2-ádico del bloque `40 TNC`, para cualquier precisión $2^N$ ($N \in \mathbb{N}$), cualquier entero impar $u_r$, cualquier residuo $A \in \mathbb{Z}/2^N\mathbb{Z}$ y cualquier signo $\varepsilon_r \in \{+1, -1\}$, cuando $s_q = 1, w_q = 1, s_r = 1$, la ecuación del segundo eje se reduce a
$$A + u_r k = A + \varepsilon_r u_r j \quad \text{en } \mathbb{Z}/2^N\mathbb{Z}.$$
El Teorema `#1591` demuestra por cancelación 2-ádica de factores impares que:
- Si $\varepsilon_r = +1$, entonces $k \equiv j \pmod{2^N}$ (**colapso diagonal**);
- Si $\varepsilon_r = -1$, entonces $k + j \equiv 0 \pmod{2^N}$ (**colapso antidiagonal**).

Junto con el extracto puro del Teorema `#1591`, el módulo verificado demuestra cuatro motores estructurales y un Teorema Maestro:

1. **Motor 1 (`puente_segundo_eje_pos1_pos2_1591`):** prueba que tanto la Posición 1 ($2 q_v - t = r_v$) como la Posición 2 ($2 t - q_v = r_v$) del segundo eje colapsan a la misma ecuación en $\mathbb{Z}/2^N\mathbb{Z}$, establece la equivalencia exacta
   $$(2 q_v - t = r_v \;\lor\; 2 t - q_v = r_v) \iff (k = \varepsilon_r j) \quad \text{en } \mathbb{Z}/2^N\mathbb{Z},$$
   y deduce la identidad cuadrática $k^2 = j^2$ en $\mathbb{Z}/2^N\mathbb{Z}$ para ambos signos $\varepsilon_r \in \{+1, -1\}$.
2. **Motor 2 (`descenso_2adico_y_cuadrado_k_j_1591`):** eleva el colapso al anillo de enteros $\mathbb{Z}$: $2^N \mid (k - j)$ si $\varepsilon_r = +1$, $2^N \mid (k + j)$ si $\varepsilon_r = -1$, $2^N \mid (k^2 - j^2)$ incondicionalmente para ambos signos, y la unicidad de la clase de $j$ en $\mathbb{Z}/2^N\mathbb{Z}$ dado $(A, u_r, k, \varepsilon_r)$.
3. **Motor 3 (`necesidad_imparidad_ur_y_contraejemplo_par_1591`):** demuestra la **necesidad estricta** de la hipótesis de imparidad $u_r \equiv 1 \pmod 2$:
   - Testigo en $\mathbb{Z}/4\mathbb{Z}$ para $\varepsilon_r = +1$ con $u_r = 2$: $(k, j) = (1, 3)$ cumple $3 + 2\cdot 1 = 3 + 2\cdot 3$ en $\mathbb{Z}/4\mathbb{Z}$ pero $1 \neq 3$;
   - Testigo en $\mathbb{Z}/4\mathbb{Z}$ para $\varepsilon_r = -1$ con $u_r = 2$: $(k, j) = (1, 1)$ cumple $3 + 2\cdot 1 = 3 - 2\cdot 1$ en $\mathbb{Z}/4\mathbb{Z}$ pero $1 + 1 \neq 0$;
   - **Contraejemplo universal:** para todo $N \ge 1$, todo $u_r$ par ($2 \mid u_r$) y todo $A \in \mathbb{Z}/2^N\mathbb{Z}$, el par $(k, j) = (0, 2^{N-1})$ satisface $A + u_r \cdot 0 = A + u_r \cdot 2^{N-1}$ en $\mathbb{Z}/2^N\mathbb{Z}$ con $0 \neq 2^{N-1}$.
4. **Motor 4 (`testigos_mod64_TNC_1591`):** testigos aritméticos exactos en el régimen real módulo $64$ ($2^6$, $u_r = 17$, $A = 3$):
   - Rama diagonal ($\varepsilon_r = +1$): $(k, j) = (7, 71)$ con $3 + 17 \cdot 7 \equiv 3 + 17 \cdot 71 \equiv 58 \pmod{64}$ y $64 \mid (71 - 7)$;
   - Rama antidiagonal ($\varepsilon_r = -1$): $(k, j) = (5, 59)$ con $3 + 17 \cdot 5 \equiv 3 - 17 \cdot 59 \equiv 24 \pmod{64}$, $5 + 59 = 64$ y $59^2 - 5^2 = 3456 = 64 \cdot 54$.
5. **Teorema Maestro (`teorema_1591_maestro_colapso_diagonal_antidiagonal_tnc`):** conjunción formal exacta del Teorema `#1591`, el puente desde Posición 1 y Posición 2 hacia $k^2 = j^2$ y $2^N \mid (k^2 - j^2)$, y el contraejemplo universal para todo $N \ge 1$ cuando $2 \mid u_r$.

### Delimitación honesta del alcance

Este resultado demuestra incondicionalmente el colapso diagonal/antidiagonal 2-ádico en el régimen $s_q = w_q = s_r = 1$ del bloque `40 TNC` (Sección 8.172, rama $c = 1$ de $N_3$). **No** cierra globalmente las `40 TNC` ni el Nivel 3 ($N_3$), ni resuelve el problema general $9/9$ para centros con $\omega(E) \ge 4$, los cuales permanecen explícitamente abiertos.

---

## English — Scientific Summary

This self-contained package formally certifies **MILO Master Index Theorem #1591** (`colapso_diagonal_y_antidiagonal_TNC_8_172`, Section 8.172 of Level 3 / $N_3$, branch $c = 1$, `40 TNC` block) in **Lean 4.36.0 + Mathlib**.

For every $2$-adic precision $2^N$ ($N \in \mathbb{N}$), every odd integer $u_r$, every $A \in \mathbb{Z}/2^N\mathbb{Z}$, and every sign $\varepsilon_r \in \{+1, -1\}$, the second-axis equation under $s_q = w_q = s_r = 1$ reduces to $A + u_r k = A + \varepsilon_r u_r j$ in $\mathbb{Z}/2^N\mathbb{Z}$ and forces $k \equiv j \pmod{2^N}$ ($\varepsilon_r = +1$) or $k + j \equiv 0 \pmod{2^N}$ ($\varepsilon_r = -1$). The verified module complements Theorem `#1591` with four structural theorems (exact equivalence from Positions 1 & 2 to $k = \varepsilon_r j$ and $k^2 = j^2$, integer divisibility $2^N \mid (k^2 - j^2)$ and uniqueness of $j$, universal counterexample $(0, 2^{N-1})$ proving strict necessity of $2 \nmid u_r$ for all $N \ge 1$, and exact mod-$64$ witnesses at $u_r = 17, A = 3$) plus a Master Theorem.

**Honest scope delimitation:** This result unconditionally establishes the $2$-adic diagonal/antidiagonal collapse in the $s_q = w_q = s_r = 1$ regime of `40 TNC` (Section 8.172). It does **not** close `40 TNC` or $N_3$ globally, nor does it resolve the general $9/9$ problem ($\omega(E) \ge 4$), which remain open.

---

## Verificación formal en Lean 4.36.0 + Mathlib

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Compilación serial:** `EXIT_CODE = 0`, `0 sorry`, `0 sorryAx`, `0 native_decide`
- **Axiomas (`#print axioms`):**
  - `testigos_mod64_TNC_1591`: `[propext, Quot.sound]`
  - `colapso_diagonal_y_antidiagonal_TNC_8_172`, `puente_segundo_eje_pos1_pos2_1591`, `descenso_2adico_y_cuadrado_k_j_1591`, `necesidad_imparidad_ur_y_contraejemplo_par_1591`, `teorema_1591_maestro_colapso_diagonal_antidiagonal_tnc`: `[propext, Classical.choice, Quot.sound]`

## Contenido del paquete (12 archivos)

1. `Articulo_Cientifico_Teorema_1591.pdf` — Artículo científico compilado (A4).
2. `Articulo_Cientifico_Teorema_1591.tex` — Fuente LaTeX del artículo científico.
3. `Demostracion_Completa_Teorema_1591.pdf` — Demostración completa paso a paso (A4).
4. `Demostracion_Completa_Teorema_1591.tex` — Fuente LaTeX de la demostración completa.
5. `README.md` — Documentación científica bilingüe (Español/English).
6. `Teorema1591ColapsoDiagonalAntidiagonalTNC.lean` — Extracto puro del Teorema `#1591`.
7. `Teorema1591ColapsoDiagonalAntidiagonalTNCVerificado.lean` — Objetivo Lake con los 4 motores estructurales y el Teorema Maestro.
8. `VERIFICACION_FINAL_LEAN.txt` — Dictamen de verificación formal y tabla de axiomas.
9. `verificacion_lean_registro.txt` — Registro literal de compilación en Lean 4.36.0.
10. `lakefile.lean` — Configuración del paquete Lake `«Teorema1591ColapsoDiagonalAntidiagonalTNC»`.
11. `lake-manifest.json` — Manifiesto sincronizado con el commit exacto de Mathlib.
12. `lean-toolchain` — Fijación de versión `leanprover/lean4:v4.36.0`.
