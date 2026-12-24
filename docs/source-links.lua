-- Resolve links between repository sources to their rendered pages.

local function encode(text)
  return (text:gsub("[^%w%-_.~]", function(char)
    return string.format("%%%02X", char:byte())
  end))
end

-- GitHub resolves a leading slash from the repository root. The site
-- puts all pages in one directory, which may be served under a prefix.
local function repository_path(target)
  local file, suffix = target:match("^([^?#]+)(.*)$")
  if not file or file:match("^%a[%w+.-]*:") or file:match("^//") then return end
  if not file:match("^/") then
    file = pandoc.path.join({pandoc.path.directory(os.getenv("AGDA_DOC_SOURCE")), file})
  end
  local parts = {}
  for part in file:gmatch("[^/]+") do
    if part == ".." then
      if #parts == 0 then return end
      table.remove(parts)
    elseif part ~= "." then
      table.insert(parts, part)
    end
  end
  return table.concat(parts, "/"), suffix
end

local function figure_path(source)
  return source and source:match("^docs/(figures/.+)$")
end

function Image(image)
  local source, suffix = repository_path(image.src)
  local figure = figure_path(source)
  if figure then
    image.src = figure .. suffix
    return image
  end
end

function Link(link)
  -- The GitHub preview links to Pages. The built site has its own copy.
  if link.target == "https://olympichek.github.io/cubical-bonak/permutahedron.html" then
    link.target = "permutahedron.html"
    return link
  end
  local source, suffix = repository_path(link.target)
  if not source then return end
  local pages = {
    ["README.md"] = "index.html",
    ["Bonak/Truncations/README.md"] = "truncations.html",
    ["Bonak/Truncations/Presheaf/README.md"] = "presheaves.html",
    ["Bonak/Parametricity/README.md"] = "parametricity.html",
    ["Bonak/Parametricity/TwoLTT/README.md"] = "two-level.html",
    ["Bonak/Lib/README.md"] = "library.html",
    ["docs/README.md"] = "documentation.html",
  }
  local page = pages[source] or figure_path(source)
  if page then
    link.target = page .. suffix
    return link
  end
  local name = source:match("^(.+)%.lagda%.md$") or source:match("^(.+)%.agda$")
  local documented = name and (name == "Everything" or name:match("^Bonak/"))
  if not documented then return end

  local fragment = suffix:match("(#.*)$") or ""
  local line_number = fragment:match("^#L(%d+)$")
  if line_number then
    local input = assert(io.open(source, "r"))
    local offset = 1
    for _ = 1, tonumber(line_number) - 1 do
      local line = assert(input:read("*l"), "Invalid source line in " .. link.target)
      offset = offset + utf8.len(line) + 1
    end
    local line = assert(input:read("*l"), "Invalid source line in " .. link.target)
    input:close()
    -- Agda uses one-based Unicode character positions, including the literate prose.
    fragment = "#" .. (offset + utf8.len(line:match("^%s*")))
  end
  -- Agda percent-encodes module names in the names of its HTML files,
  -- and a URL encodes that file name once more.
  link.target = encode(encode(name:gsub("/", "."))) .. ".html" .. fragment
  return link
end
