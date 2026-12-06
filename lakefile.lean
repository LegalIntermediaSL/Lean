import Lake
open Lake DSL

package «LeanTT» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «demostraciones_matematicas» where
  globs := #[.submodules `demostraciones_matematicas]

@[default_target]
lean_lib «LeanTT» where
  -- Compila los 81 módulos, los talleres resueltos y las demostraciones matemáticas.
  -- Las plantillas con huecos de practica/ se trabajan de forma independiente.

@[default_target]
lean_exe «leantt» where
  root := `Main
